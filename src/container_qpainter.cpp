// Copyright (C) 2021 The Qt Company Ltd.
// SPDX-License-Identifier: LicenseRef-Qt-Commercial OR GPL-3.0-only WITH Qt-GPL-exception-1.0

#include "container_qpainter.h"
#include "container_qpainter_p.h"

#if QT_CONFIG(clipboard)
#include <QClipboard>
#endif
#include <QCursor>
#include <QDebug>
#include <QDir>
#include <QFont>
#include <QFontDatabase>
#include <QFontMetrics>
#include <QGuiApplication>
#include <QLoggingCategory>
#include <QConicalGradient>
#include <QLinearGradient>
#include <QPainter>
#include <QPainterPath>
#include <QPalette>
#include <QRadialGradient>
#include <QRegularExpression>
#include <QScreen>
#include <QTextLayout>
#include <QUrl>

#include <algorithm>
#include <cmath>

// @media support toggle.
//
// 1 = report the real viewport size and re-evaluate @media on resize, so responsive
//     pages (Bootstrap `@media (min-width: …)` grids etc.) work. REQUIRES the local
//     litehtml fix for the percentage max-width flex collapse
//     (litehtml#459, see 3rdparty/litehtml/src/render_item.cpp).
// 0 = old/safe behaviour for an UNPATCHED litehtml: media features report a 0 viewport
//     so the buggy desktop grid stays off and pages render as a readable full-width
//     mobile-first stack.
#define QLITEHTML_LITEHTML_459_FIXED 1

const int kDragDistance = 5;

using Font = QFont;
using Context = QPainter;

#ifdef Q_STATIC_LOGGING_CATEGORY
Q_STATIC_LOGGING_CATEGORY(log, "qlitehtml", QtCriticalMsg)
#else
static Q_LOGGING_CATEGORY(log, "qlitehtml", QtCriticalMsg)
#endif

static QFont toQFont(litehtml::uint_ptr hFont)
{
    return *reinterpret_cast<Font *>(hFont);
}

static QPainter *toQPainter(litehtml::uint_ptr hdc)
{
    return reinterpret_cast<Context *>(hdc);
}

static QRect toQRect(litehtml::position position)
{
    // Round the edges (not width/height) so that adjacent boxes sharing an edge
    // round to the same integer coordinate and do not leave 1px seams/overlaps.
    const int left = qRound(position.x);
    const int top = qRound(position.y);
    const int right = qRound(position.x + position.width);
    const int bottom = qRound(position.y + position.height);
    return QRect(left, top, right - left, bottom - top);
}

static QPainterPath roundedRectPath(const litehtml::position &pos,
                                    const litehtml::border_radiuses &r)
{
    const qreal x = pos.left();
    const qreal y = pos.top();
    const qreal right = pos.right();
    const qreal bottom = pos.bottom();

    QPainterPath path;
    // top-left
    if (r.top_left_x > 0 && r.top_left_y > 0) {
        path.moveTo(x, y + r.top_left_y);
        path.arcTo(x, y, 2 * r.top_left_x, 2 * r.top_left_y, 180, -90);
    } else {
        path.moveTo(x, y);
    }
    // top-right
    if (r.top_right_x > 0 && r.top_right_y > 0) {
        path.lineTo(right - r.top_right_x, y);
        path.arcTo(right - 2 * r.top_right_x, y, 2 * r.top_right_x, 2 * r.top_right_y, 90, -90);
    } else {
        path.lineTo(right, y);
    }
    // bottom-right
    if (r.bottom_right_x > 0 && r.bottom_right_y > 0) {
        path.lineTo(right, bottom - r.bottom_right_y);
        path.arcTo(right - 2 * r.bottom_right_x,
                   bottom - 2 * r.bottom_right_y,
                   2 * r.bottom_right_x,
                   2 * r.bottom_right_y,
                   0,
                   -90);
    } else {
        path.lineTo(right, bottom);
    }
    // bottom-left
    if (r.bottom_left_x > 0 && r.bottom_left_y > 0) {
        path.lineTo(x + r.bottom_left_x, bottom);
        path.arcTo(x, bottom - 2 * r.bottom_left_y, 2 * r.bottom_left_x, 2 * r.bottom_left_y, 270, -90);
    } else {
        path.lineTo(x, bottom);
    }
    path.closeSubpath();
    return path;
}

static bool isVisible(const litehtml::element::ptr &element)
{
    // TODO render_item::is_visible() would also take m_skip into account, so this might be wrong
    return element->css().get_display() != litehtml::display_none
           && element->css().get_visibility() == litehtml::visibility_visible;
}

static litehtml::elements_list path(const litehtml::element::ptr &element)
{
    litehtml::elements_list result;
    litehtml::element::ptr current = element;
    while (current) {
        result.push_back(current);
        current = current->parent();
    }
    std::reverse(std::begin(result), std::end(result));
    return result;
}

// <parent, first_different_child_a, first_different_child_b>
static std::tuple<litehtml::element::ptr, litehtml::element::ptr, litehtml::element::ptr>
getCommonParent(const litehtml::elements_list &a, const litehtml::elements_list &b)
{
    litehtml::element::ptr parent;
    auto ait = a.cbegin();
    auto bit = b.cbegin();
    while (ait != a.cend() && bit != b.cend()) {
        if (*ait != *bit)
            return {parent, *ait, *bit};
        parent = *ait;
        ++ait;
        ++bit;
    }
    return {parent,
            (ait != a.cend() ? *ait : litehtml::element::ptr()),
            (bit != b.cend() ? *bit : litehtml::element::ptr())};
}

static std::pair<Selection::Element, Selection::Element> getStartAndEnd(const Selection::Element &a,
                                                                        const Selection::Element &b)
{
    if (a.element == b.element) {
        if (a.index <= b.index)
            return {a, b};
        return {b, a};
    }
    const litehtml::elements_list aPath = path(a.element);
    const litehtml::elements_list bPath = path(b.element);
    litehtml::element::ptr commonParent;
    litehtml::element::ptr aBranch;
    litehtml::element::ptr bBranch;
    std::tie(commonParent, aBranch, bBranch) = getCommonParent(aPath, bPath);
    if (!commonParent) {
        qWarning() << "internal error: litehtml elements do not have common parent";
        return {a, b};
    }
    if (commonParent == a.element)
        return {a, a}; // 'a' already contains 'b'
    if (commonParent == b.element)
        return {b, b};
    // find out if a or b is first in the child sub-trees of commonParent
    for (const litehtml::element::ptr &child : commonParent->children()) {
        if (child == aBranch)
            return {a, b};
        if (child == bBranch)
            return {b, a};
    }
    qWarning() << "internal error: failed to find out order of litehtml elements";
    return {a, b};
}

// 1) stops right away if element == stop, otherwise stops whenever stop element is encountered
// 2) moves down the first children from element until there is none anymore
static litehtml::element::ptr firstLeaf(const litehtml::element::ptr &element,
                                        const litehtml::element::ptr &stop)
{
    if (element == stop)
        return element;
    litehtml::element::ptr current = element;
    while (current != stop && !current->children().empty())
        current = current->children().front();
    return current;
}

// 1) stops right away if element == stop, otherwise stops whenever stop element is encountered
// 2) starts at next sibling (up the hierarchy chain) if possible, otherwise root
// 3) returns first leaf of the element found in 2
static litehtml::element::ptr nextLeaf(const litehtml::element::ptr &element,
                                       const litehtml::element::ptr &stop)
{
    if (element == stop)
        return element;
    litehtml::element::ptr current = element;
    if (!current->is_root()) {
        // find next sibling
        const litehtml::element::ptr parent = current->parent();
        const litehtml::elements_list &children = parent->children();
        auto childIt = std::find_if(children.cbegin(),
                                    children.cend(),
                                    [&current](const litehtml::element::ptr &e) {
                                        return e == current;
                                    });
        if (childIt == children.cend()) {
            qWarning() << "internal error: filed to find litehtml child element in parent";
            return stop;
        }
        ++childIt;
        if (childIt == children.cend()) // no sibling, move up
            return nextLeaf(parent, stop);
        current = *childIt;
    }
    return firstLeaf(current, stop);
}

static Selection::Element selectionDetails(const litehtml::element::ptr &element,
                                           const QString &text,
                                           const QPoint &pos)
{
    // shortcut, which _might_ not really be correct
    if (!element->children().empty())
        return {element, -1, -1}; // everything selected
    const QFont &font = toQFont(element->css().get_font());
    const QFontMetrics fm(font);
    int previous = 0;
    for (int i = 0; i < text.size(); ++i) {
        const int width = fm.size(0, text.left(i + 1)).width();
        if ((width + previous) / 2 >= pos.x())
            return {element, i, previous};
        previous = width;
    }
    return {element, int(text.size()), previous};
}

// Returns whether the intended child was found and stop.
// Does a depth-first iteration over elements that "pos" is inside, and executes
// \a action with them. If \a action returns \c true, the iteration is stopped.
static bool deepest_child_at_point(const litehtml::element::ptr &element,
                                   const QPoint &pos,
                                   const QPoint &viewportPos,
                                   const std::function<bool(const litehtml::element::ptr &)> &action,
                                   int level = 0)
{
    // TODO are there elements for which we should take viewportPos into account instead?
    // E.g. fixed position elements?
    if (!element)
        return false /*continue iterating*/;
    const QRect placement = toQRect(element->get_placement());
    // Do not continue down elements that do not cover the position. Exceptions:
    // - elements with 0 size (includes anchors and other weird elements)
    // - html and body, which for some reason have size == viewport size
    if (!placement.size().isEmpty() && element->tag() != litehtml::_html_
        && element->tag() != litehtml::_body_ && !placement.contains(pos)) {
        return false /*continue iterating*/;
    }
    // qDebug() << qPrintable(QString(level * 2, ' ')) << element->dump_get_name() << placement << pos;

    const litehtml::elements_list &children = element->children();
    for (auto it = children.cbegin(); it != children.cend(); ++it) {
        if (deepest_child_at_point(*it, pos, viewportPos, action, level + 1))
            return true;
    }
    if (placement.contains(pos))
        return action(element);
    return false /*continue iterating*/;
}

static Selection::Element selection_element_at_point(const litehtml::element::ptr &element,
                                                     const QPoint &pos,
                                                     const QPoint &viewportPos,
                                                     Selection::Mode mode)
{
    Selection::Element result;
    deepest_child_at_point(element,
                           pos,
                           viewportPos,
                           [mode, &result, &pos](const litehtml::element::ptr &element) {
                               const QRect placement = toQRect(element->get_placement());
                               std::string text;
                               element->get_text(text);
                               if (!text.empty()) {
                                   result = mode == Selection::Mode::Free
                                                ? selectionDetails(element,
                                                                   QString::fromStdString(text),
                                                                   pos - placement.topLeft())
                                                : Selection::Element({element, -1, -1});
                                   return true;
                               }
                               return false; /*continue*/
                           });
    return result;
}

// CSS: 400 == normal, 700 == bold.
// Qt5: 50 == normal, 75 == bold
// Qt6: == CSS
static QFont::Weight cssWeightToQtWeight(int cssWeight)
{
#if QT_VERSION >= QT_VERSION_CHECK(6, 0, 0)
    return QFont::Weight(cssWeight);
#else
    if (cssWeight <= 400)
        return QFont::Weight(cssWeight * 50 / 400);
    if (cssWeight >= 700)
        return QFont::Weight(75 + (cssWeight - 700) * 25 / 300);
    return QFont::Weight(50 + (cssWeight - 400) * 25 / 300);
#endif
}

static QFont::Style toQFontStyle(litehtml::font_style style)
{
    switch (style) {
    case litehtml::font_style_normal:
        return QFont::StyleNormal;
    case litehtml::font_style_italic:
        return QFont::StyleItalic;
    }
    // should not happen
    qWarning(log) << "Unknown litehtml font style:" << style;
    return QFont::StyleNormal;
}

static QColor toQColor(const litehtml::web_color &color)
{
    return {color.red, color.green, color.blue, color.alpha};
}

static Qt::PenStyle borderPenStyle(litehtml::border_style style)
{
    switch (style) {
    case litehtml::border_style_dotted:
        return Qt::DotLine;
    case litehtml::border_style_dashed:
        return Qt::DashLine;
    case litehtml::border_style_solid:
        return Qt::SolidLine;
    default:
        qWarning(log) << "Unsupported border style:" << style;
    }
    return Qt::SolidLine;
}

static QPen borderPen(const litehtml::border &border)
{
    return {toQColor(border.color), qreal(border.width), borderPenStyle(border.style)};
}

static QCursor toQCursor(const QString &c)
{
    if (c == "alias")
        return {Qt::PointingHandCursor}; // ???
    if (c == "all-scroll")
        return {Qt::SizeAllCursor};
    if (c == "auto")
        return {Qt::ArrowCursor}; // ???
    if (c == "cell")
        return {Qt::UpArrowCursor};
    if (c == "context-menu")
        return {Qt::ArrowCursor}; // ???
    if (c == "col-resize")
        return {Qt::SplitHCursor};
    if (c == "copy")
        return {Qt::DragCopyCursor};
    if (c == "crosshair")
        return {Qt::CrossCursor};
    if (c == "default")
        return {Qt::ArrowCursor};
    if (c == "e-resize")
        return {Qt::SizeHorCursor}; // ???
    if (c == "ew-resize")
        return {Qt::SizeHorCursor};
    if (c == "grab")
        return {Qt::OpenHandCursor};
    if (c == "grabbing")
        return {Qt::ClosedHandCursor};
    if (c == "help")
        return {Qt::WhatsThisCursor};
    if (c == "move")
        return {Qt::SizeAllCursor};
    if (c == "n-resize")
        return {Qt::SizeVerCursor}; // ???
    if (c == "ne-resize")
        return {Qt::SizeBDiagCursor}; // ???
    if (c == "nesw-resize")
        return {Qt::SizeBDiagCursor};
    if (c == "ns-resize")
        return {Qt::SizeVerCursor};
    if (c == "nw-resize")
        return {Qt::SizeFDiagCursor}; // ???
    if (c == "nwse-resize")
        return {Qt::SizeFDiagCursor};
    if (c == "no-drop")
        return {Qt::ForbiddenCursor};
    if (c == "none")
        return {Qt::BlankCursor};
    if (c == "not-allowed")
        return {Qt::ForbiddenCursor};
    if (c == "pointer")
        return {Qt::PointingHandCursor};
    if (c == "progress")
        return {Qt::BusyCursor};
    if (c == "row-resize")
        return {Qt::SplitVCursor};
    if (c == "s-resize")
        return {Qt::SizeVerCursor}; // ???
    if (c == "se-resize")
        return {Qt::SizeFDiagCursor}; // ???
    if (c == "sw-resize")
        return {Qt::SizeBDiagCursor}; // ???
    if (c == "text")
        return {Qt::IBeamCursor};
    if (c == "url")
        return {Qt::ArrowCursor}; // ???
    if (c == "w-resize")
        return {Qt::SizeHorCursor}; // ???
    if (c == "wait")
        return {Qt::BusyCursor};
    if (c == "zoom-in")
        return {Qt::ArrowCursor}; // ???
    qWarning(log) << QString("unknown cursor property \"%1\"").arg(c).toUtf8().constData();
    return {Qt::ArrowCursor};
}

bool Selection::isValid() const
{
    return !selection.isEmpty();
}

void Selection::update()
{
    const auto addElement = [this](const Selection::Element &element,
                                   const Selection::Element &end = {}) {
        std::string elemText;
        element.element->get_text(elemText);
        const QString textStr = QString::fromStdString(elemText);
        if (!textStr.isEmpty()) {
            QRect rect = toQRect(element.element->get_placement()).adjusted(-1, -1, 1, 1);
            if (element.index < 0) { // fully selected
                text += textStr;
            } else if (end.element) { // select from element "to end"
                if (element.element == end.element) {
                    // end.index is guaranteed to be >= element.index by caller, same for x
                    text += textStr.mid(element.index, end.index - element.index);
                    const int left = rect.left();
                    rect.setLeft(left + element.x);
                    rect.setRight(left + end.x);
                } else {
                    text += textStr.mid(element.index);
                    rect.setLeft(rect.left() + element.x);
                }
            } else { // select from start of element
                text += textStr.left(element.index);
                rect.setRight(rect.left() + element.x);
            }
            selection.append(rect);
        }
    };

    if (startElem.element && endElem.element) {
        // Edge cases:
        // start and end elements could be reversed or children of each other
        Selection::Element start;
        Selection::Element end;
        std::tie(start, end) = getStartAndEnd(startElem, endElem);

        selection.clear();
        text.clear();

        // Treats start element as a leaf even if it isn't, because it already contains all its
        // children
        addElement(start, end);
        if (start.element != end.element) {
            litehtml::element::ptr current = start.element;
            do {
                current = nextLeaf(current, end.element);
                if (current == end.element)
                    addElement(end);
                else
                    addElement({current, -1, -1});
            } while (current != end.element);
        }
    } else {
        selection = {};
        text.clear();
    }
#if QT_CONFIG(clipboard)
    QClipboard *cb = QGuiApplication::clipboard();
    if (cb->supportsSelection())
        cb->setText(text, QClipboard::Selection);
#endif
}

QRect Selection::boundingRect() const
{
    QRect rect;
    for (const QRect &r : selection)
        rect = rect.united(r);
    return rect;
}

DocumentContainer::DocumentContainer()
    : d(new DocumentContainerPrivate)
{}

DocumentContainer::~DocumentContainer() = default;

litehtml::uint_ptr DocumentContainerPrivate::create_font(const litehtml::font_description &descr,
                                                         const litehtml::document *doc,
                                                         litehtml::font_metrics *fm)
{
    Q_UNUSED(doc)
    const int size = qRound(descr.size);
    const int weight = descr.weight;
    const litehtml::font_style italic = descr.style;
    const int decoration = descr.decoration_line;
    const QStringList splitNames = QString::fromUtf8(descr.family.c_str())
                                       .split(',', Qt::SkipEmptyParts);
    QStringList familyNames;
    std::transform(splitNames.cbegin(),
                   splitNames.cend(),
                   std::back_inserter(familyNames),
                   [this](const QString &s) {
                       // clean whitespace and quotes
                       QString name = s.trimmed();
                       if (name.startsWith('\"'))
                           name = name.mid(1);
                       if (name.endsWith('\"'))
                           name.chop(1);
                       const QString lowerName = name.toLower();
                       if (lowerName == "serif")
                           return serifFont();
                       if (lowerName == "sans-serif")
                           return sansSerifFont();
                       if (lowerName == "monospace")
                           return monospaceFont();
                       return name;
                   });
    auto font = new QFont();
    font->setFamilies(familyNames);
    font->setPixelSize(size);
    font->setWeight(cssWeightToQtWeight(weight));
    font->setStyle(toQFontStyle(italic));
    font->setStyleStrategy(m_antialias ? QFont::PreferAntialias : QFont::NoAntialias);
    if (decoration & litehtml::text_decoration_line_underline)
        font->setUnderline(true);
    if (decoration & litehtml::text_decoration_line_overline)
        font->setOverline(true);
    if (decoration & litehtml::text_decoration_line_line_through)
        font->setStrikeOut(true);
    if (fm) {
        const QFontMetrics metrics(*font);
        fm->font_size = size;
        fm->height = metrics.height();
        fm->ascent = metrics.ascent();
        fm->descent = metrics.descent();
        fm->x_height = metrics.xHeight();
        fm->ch_width = metrics.horizontalAdvance(QLatin1Char('0'));
        fm->draw_spaces = true;
        // Baseline shifts for sub-/superscripts. litehtml relies on these
        // (see line_box.cpp); all reference containers use size/5 and size/3.
        fm->sub_shift = size / 5;
        fm->super_shift = size / 3;
    }
    return reinterpret_cast<litehtml::uint_ptr>(font);
}

void DocumentContainerPrivate::delete_font(litehtml::uint_ptr hFont)
{
    auto font = reinterpret_cast<Font *>(hFont);
    delete font;
}

litehtml::pixel_t DocumentContainerPrivate::text_width(const char *text, litehtml::uint_ptr hFont)
{
    const QFontMetrics fm(toQFont(hFont));
    return fm.horizontalAdvance(QString::fromUtf8(text));
}

void DocumentContainerPrivate::draw_text(litehtml::uint_ptr hdc,
                                         const char *text,
                                         litehtml::uint_ptr hFont,
                                         litehtml::web_color color,
                                         const litehtml::position &pos)
{
    auto painter = toQPainter(hdc);
    painter->setFont(toQFont(hFont));
    painter->setPen(toQColor(color));
    painter->drawText(toQRect(pos), 0, QString::fromUtf8(text));
}

litehtml::pixel_t DocumentContainerPrivate::pt_to_px(float pt) const
{
    if (!m_paintDevice)
        return pt; // sensible fallback if called before a paint device is set
    // magic factor of 11/12 to account for differences to webengine/webkit
    return m_paintDevice->physicalDpiY() * pt * 11 / m_paintDevice->logicalDpiY() / 12;
}

litehtml::pixel_t DocumentContainerPrivate::get_default_font_size() const
{
    // litehtml interprets the returned value as pixels. QFont::pointSize() returns -1
    // when the font was created with a pixel size, so handle both cases.
    if (m_defaultFont.pixelSize() > 0)
        return m_defaultFont.pixelSize();
    if (m_defaultFont.pointSize() > 0)
        return m_defaultFont.pointSize();
    return 16;
}

const char *DocumentContainerPrivate::get_default_font_name() const
{
    return m_defaultFontFamilyName.constData();
}

void DocumentContainerPrivate::draw_list_marker(litehtml::uint_ptr hdc,
                                                const litehtml::list_marker &marker)
{
    auto painter = toQPainter(hdc);
    if (marker.image.empty()) {
        if (marker.marker_type == litehtml::list_style_type_square) {
            painter->setPen(Qt::NoPen);
            painter->setBrush(toQColor(marker.color));
            painter->drawRect(toQRect(marker.pos));
        } else if (marker.marker_type == litehtml::list_style_type_disc) {
            painter->setPen(Qt::NoPen);
            painter->setBrush(toQColor(marker.color));
            painter->drawEllipse(toQRect(marker.pos));
        } else if (marker.marker_type == litehtml::list_style_type_circle) {
            painter->setPen(toQColor(marker.color));
            painter->setBrush(Qt::NoBrush);
            painter->drawEllipse(toQRect(marker.pos));
        } else {
            // TODO we do not get information about index and font for e.g. decimal / roman
            // at least draw a bullet
            painter->setPen(Qt::NoPen);
            painter->setBrush(toQColor(marker.color));
            painter->drawEllipse(toQRect(marker.pos));
            qWarning(log) << "list marker of type" << marker.marker_type << "not supported";
        }
    } else {
        const QPixmap pixmap = getPixmap(QString::fromStdString(marker.image),
                                         QString::fromStdString(marker.baseurl));
        painter->drawPixmap(toQRect(marker.pos), pixmap);
    }
}

void DocumentContainerPrivate::load_image(const char *src, const char *baseurl, bool redraw_on_ready)
{
    const auto qtSrc = QString::fromUtf8(src);
    const auto qtBaseUrl = QString::fromUtf8(baseurl);
    Q_UNUSED(redraw_on_ready)
    qDebug(log) << "load_image:" << QString("src = \"%1\";").arg(qtSrc).toUtf8().constData()
                << QString("base = \"%1\"").arg(qtBaseUrl).toUtf8().constData();
    const QUrl url = resolveUrl(qtSrc, qtBaseUrl);
    if (m_pixmaps.contains(url))
        return;

    QPixmap pixmap;
    if (m_dataCallback)
        pixmap.loadFromData(m_dataCallback(url));
    m_pixmaps.insert(url, pixmap);
}

void DocumentContainerPrivate::get_image_size(const char *src,
                                              const char *baseurl,
                                              litehtml::size &sz)
{
    const auto qtSrc = QString::fromUtf8(src);
    const auto qtBaseUrl = QString::fromUtf8(baseurl);
    if (qtSrc.isEmpty()) // for some reason that happens
        return;
    qDebug(log) << "get_image_size:" << QString("src = \"%1\";").arg(qtSrc).toUtf8().constData()
                << QString("base = \"%1\"").arg(qtBaseUrl).toUtf8().constData();
    const QPixmap pm = getPixmap(qtSrc, qtBaseUrl);
    sz.width = pm.width();
    sz.height = pm.height();
}

void DocumentContainerPrivate::drawSelection(QPainter *painter, const QRect &clip) const
{
    painter->save();
    painter->setClipRect(clip, Qt::IntersectClip);
    for (const QRect &r : m_selection.selection) {
        const QRect clientRect = r.translated(-m_scrollPosition);
        const QPalette palette = m_paletteCallback();
        painter->fillRect(clientRect, palette.brush(QPalette::Highlight));
    }
    painter->restore();
}

static bool isInBody(const litehtml::element::ptr &e)
{
    litehtml::element::ptr current = e;
    while (current && QString::fromUtf8(current->get_tagName()).toLower() != "body")
        current = current->parent();
    return (bool)current;
}

void DocumentContainerPrivate::buildIndex()
{
    m_index.elementToIndex.clear();
    m_index.indexToElement.clear();
    m_index.text.clear();

    int index = 0;
    bool inBody = false;
    litehtml::element::ptr current = firstLeaf(m_document->root(), nullptr);
    while (current != m_document->root()) {
        m_index.elementToIndex.insert({current, index});
        if (!inBody)
            inBody = isInBody(current);
        if (inBody && isVisible(current)) {
            std::string text;
            current->get_text(text);
            if (!text.empty()) {
                m_index.indexToElement.push_back({index, current});
                const QString str = QString::fromStdString(text);
                m_index.text += str;
                index += str.size();
            }
        }
        current = nextLeaf(current, m_document->root());
    }
}

void DocumentContainerPrivate::updateSelection()
{
    const QString oldText = m_selection.text;
    m_selection.update();
    if (!m_clipboardCallback)
        return;

    const QString newText = m_selection.text;
    if (oldText.isEmpty() && !newText.isEmpty())
        m_clipboardCallback(true);
    else if (!oldText.isEmpty() && newText.isEmpty())
        m_clipboardCallback(false);
}

void DocumentContainerPrivate::clearSelection()
{
    const QString oldText = m_selection.text;
    m_selection = {};
    if (!m_clipboardCallback)
        return;

    if (!oldText.isEmpty())
        m_clipboardCallback(false);
}

void DocumentContainerPrivate::applyClips(QPainter *painter) const
{
    for (const ClipBox &clip : m_clips)
        painter->setClipPath(roundedRectPath(clip.box, clip.radius), Qt::IntersectClip);
}

void DocumentContainerPrivate::clipBackgroundLayer(QPainter *painter,
                                                   const litehtml::background_layer &layer) const
{
    painter->setClipPath(roundedRectPath(layer.border_box, layer.border_radius), Qt::IntersectClip);
    painter->setClipRect(toQRect(layer.clip_box), Qt::IntersectClip);
}

// Computes the tile origins for a background layer, mirroring litehtml's repeat logic,
// and invokes \a draw for each tile origin. The tile size is the origin_box size.
static void forEachBackgroundTile(const litehtml::background_layer &layer,
                                  const std::function<void(qreal x, qreal y)> &draw)
{
    const qreal tileW = layer.origin_box.width;
    const qreal tileH = layer.origin_box.height;
    if (tileW <= 0 || tileH <= 0)
        return;

    qreal startX = layer.origin_box.x;
    int numX = 1;
    qreal startY = layer.origin_box.y;
    int numY = 1;

    const bool repeatX = layer.repeat == litehtml::background_repeat_repeat_x
                         || layer.repeat == litehtml::background_repeat_repeat;
    const bool repeatY = layer.repeat == litehtml::background_repeat_repeat_y
                         || layer.repeat == litehtml::background_repeat_repeat;

    if (repeatX) {
        if (layer.origin_box.left() > layer.clip_box.left()) {
            int numLeft = int((layer.origin_box.left() - layer.clip_box.left()) / tileW);
            if (layer.origin_box.left() - numLeft * tileW > layer.clip_box.left())
                ++numLeft;
            startX = layer.origin_box.left() - numLeft * tileW;
            numX += numLeft;
        }
        if (layer.origin_box.right() < layer.clip_box.right()) {
            int numRight = int((layer.clip_box.right() - layer.origin_box.right()) / tileW);
            if (layer.origin_box.left() + numRight * tileW < layer.clip_box.right())
                ++numRight;
            numX += numRight;
        }
    }
    if (repeatY) {
        if (layer.origin_box.top() > layer.clip_box.top()) {
            int numTop = int((layer.origin_box.top() - layer.clip_box.top()) / tileH);
            if (layer.origin_box.top() - numTop * tileH > layer.clip_box.top())
                ++numTop;
            startY = layer.origin_box.top() - numTop * tileH;
            numY += numTop;
        }
        if (layer.origin_box.bottom() < layer.clip_box.bottom()) {
            int numBottom = int((layer.clip_box.bottom() - layer.origin_box.bottom()) / tileH);
            if (layer.origin_box.bottom() + numBottom * tileH < layer.clip_box.bottom())
                ++numBottom;
            numY += numBottom;
        }
    }

    for (int ix = 0; ix < numX; ++ix) {
        for (int iy = 0; iy < numY; ++iy)
            draw(startX + ix * tileW, startY + iy * tileH);
    }
}

static QGradientStops toGradientStops(
    const std::vector<litehtml::background_layer::color_point> &points)
{
    QGradientStops stops;
    stops.reserve(int(points.size()));
    for (const litehtml::background_layer::color_point &p : points)
        stops.append({qBound(0.0, double(p.offset), 1.0), toQColor(p.color)});
    return stops;
}

void DocumentContainerPrivate::draw_solid_fill(litehtml::uint_ptr hdc,
                                               const litehtml::background_layer &layer,
                                               const litehtml::web_color &color)
{
    if (color == litehtml::web_color::transparent)
        return;
    auto painter = toQPainter(hdc);
    painter->save();
    applyClips(painter);
    clipBackgroundLayer(painter, layer);
    painter->setPen(Qt::NoPen);
    painter->setBrush(toQColor(color));
    painter->drawRect(toQRect(layer.clip_box));
    drawSelection(painter, toQRect(layer.border_box));
    painter->restore();
}

void DocumentContainerPrivate::draw_image(litehtml::uint_ptr hdc,
                                          const litehtml::background_layer &layer,
                                          const std::string &url,
                                          const std::string &base_url)
{
    if (url.empty() || (layer.clip_box.width == 0 && layer.clip_box.height == 0))
        return;
    auto painter = toQPainter(hdc);
    const QPixmap pixmap = getPixmap(QString::fromStdString(url), QString::fromStdString(base_url));
    if (pixmap.isNull())
        return;
    painter->save();
    applyClips(painter);
    clipBackgroundLayer(painter, layer);
    const int w = qRound(layer.origin_box.width);
    const int h = qRound(layer.origin_box.height);
    forEachBackgroundTile(layer, [&](qreal x, qreal y) {
        painter->drawPixmap(QRect(qRound(x), qRound(y), w, h), pixmap);
    });
    painter->restore();
}

void DocumentContainerPrivate::draw_linear_gradient(
    litehtml::uint_ptr hdc,
    const litehtml::background_layer &layer,
    const litehtml::background_layer::linear_gradient &gradient)
{
    auto painter = toQPainter(hdc);
    painter->save();
    applyClips(painter);
    clipBackgroundLayer(painter, layer);
    const QGradientStops stops = toGradientStops(gradient.color_points);
    forEachBackgroundTile(layer, [&](qreal x, qreal y) {
        const qreal ox = x - layer.origin_box.x;
        const qreal oy = y - layer.origin_box.y;
        QLinearGradient g(gradient.start.x + ox,
                          gradient.start.y + oy,
                          gradient.end.x + ox,
                          gradient.end.y + oy);
        g.setStops(stops);
        painter->fillRect(QRectF(x, y, layer.origin_box.width, layer.origin_box.height), g);
    });
    painter->restore();
}

void DocumentContainerPrivate::draw_radial_gradient(
    litehtml::uint_ptr hdc,
    const litehtml::background_layer &layer,
    const litehtml::background_layer::radial_gradient &gradient)
{
    auto painter = toQPainter(hdc);
    painter->save();
    applyClips(painter);
    clipBackgroundLayer(painter, layer);
    const QGradientStops stops = toGradientStops(gradient.color_points);
    const qreal rx = gradient.radius.x;
    const qreal ry = gradient.radius.y;
    forEachBackgroundTile(layer, [&](qreal x, qreal y) {
        const qreal cx = gradient.position.x + (x - layer.origin_box.x);
        const qreal cy = gradient.position.y + (y - layer.origin_box.y);
        QRadialGradient g(cx, cy, rx > 0 ? rx : 1.0);
        g.setStops(stops);
        const QRectF tile(x, y, layer.origin_box.width, layer.origin_box.height);
        if (rx > 0 && ry > 0 && rx != ry) {
            const qreal s = ry / rx;
            // The painter y-scale by s (about the center) turns the radius-rx circle into
            // the intended rx*s == ry ellipse. Fill an inverse-scaled rectangle so that,
            // after the transform, the painted device region still covers the whole tile
            // (otherwise the scaled tile leaves unpainted bands).
            const QRectF inv(tile.left(),
                             cy + (tile.top() - cy) / s,
                             tile.width(),
                             tile.height() / s);
            painter->save();
            painter->translate(cx, cy);
            painter->scale(1.0, s);
            painter->translate(-cx, -cy);
            painter->fillRect(inv, g);
            painter->restore();
        } else {
            painter->fillRect(tile, g);
        }
    });
    painter->restore();
}

void DocumentContainerPrivate::draw_conic_gradient(
    litehtml::uint_ptr hdc,
    const litehtml::background_layer &layer,
    const litehtml::background_layer::conic_gradient &gradient)
{
    auto painter = toQPainter(hdc);
    painter->save();
    applyClips(painter);
    clipBackgroundLayer(painter, layer);
    // CSS conic starts at the top (12 o'clock) and goes clockwise. Qt's QConicalGradient
    // measures angles counter-clockwise from the positive x-axis, so reflect both the
    // start angle and the stop offsets.
    QGradientStops stops;
    stops.reserve(int(gradient.color_points.size()));
    for (const litehtml::background_layer::color_point &p : gradient.color_points)
        stops.append({qBound(0.0, 1.0 - double(p.offset), 1.0), toQColor(p.color)});
    std::sort(stops.begin(), stops.end(), [](const QGradientStop &a, const QGradientStop &b) {
        return a.first < b.first;
    });
    const qreal startAngle = 90.0 - gradient.angle;
    forEachBackgroundTile(layer, [&](qreal x, qreal y) {
        const qreal cx = gradient.position.x + (x - layer.origin_box.x);
        const qreal cy = gradient.position.y + (y - layer.origin_box.y);
        QConicalGradient g(cx, cy, startAngle);
        g.setStops(stops);
        painter->fillRect(QRectF(x, y, layer.origin_box.width, layer.origin_box.height), g);
    });
    painter->restore();
}

void DocumentContainerPrivate::draw_borders(litehtml::uint_ptr hdc,
                                            const litehtml::borders &borders,
                                            const litehtml::position &draw_pos,
                                            bool root)
{
    Q_UNUSED(root)
    // TODO: special border styles
    auto painter = toQPainter(hdc);
    painter->save();
    applyClips(painter);
    if (borders.top.style != litehtml::border_style_none
        && borders.top.style != litehtml::border_style_hidden) {
        painter->setPen(borderPen(borders.top));
        painter->drawLine(draw_pos.left() + borders.radius.top_left_x,
                          draw_pos.top(),
                          draw_pos.right() - borders.radius.top_right_x,
                          draw_pos.top());
        painter->drawArc(draw_pos.left(),
                         draw_pos.top(),
                         2 * borders.radius.top_left_x,
                         2 * borders.radius.top_left_y,
                         90 * 16,
                         90 * 16);
        painter->drawArc(draw_pos.right() - 2 * borders.radius.top_right_x,
                         draw_pos.top(),
                         2 * borders.radius.top_right_x,
                         2 * borders.radius.top_right_y,
                         0,
                         90 * 16);
    }
    if (borders.bottom.style != litehtml::border_style_none
        && borders.bottom.style != litehtml::border_style_hidden) {
        painter->setPen(borderPen(borders.bottom));
        painter->drawLine(draw_pos.left() + borders.radius.bottom_left_x,
                          draw_pos.bottom(),
                          draw_pos.right() - borders.radius.bottom_right_x,
                          draw_pos.bottom());
        painter->drawArc(draw_pos.left(),
                         draw_pos.bottom() - 2 * borders.radius.bottom_left_y,
                         2 * borders.radius.bottom_left_x,
                         2 * borders.radius.bottom_left_y,
                         180 * 16,
                         90 * 16);
        painter->drawArc(draw_pos.right() - 2 * borders.radius.bottom_right_x,
                         draw_pos.bottom() - 2 * borders.radius.bottom_right_y,
                         2 * borders.radius.bottom_right_x,
                         2 * borders.radius.bottom_right_y,
                         270 * 16,
                         90 * 16);
    }
    if (borders.left.style != litehtml::border_style_none
        && borders.left.style != litehtml::border_style_hidden) {
        painter->setPen(borderPen(borders.left));
        painter->drawLine(draw_pos.left(),
                          draw_pos.top() + borders.radius.top_left_y,
                          draw_pos.left(),
                          draw_pos.bottom() - borders.radius.bottom_left_y);
    }
    if (borders.right.style != litehtml::border_style_none
        && borders.right.style != litehtml::border_style_hidden) {
        painter->setPen(borderPen(borders.right));
        painter->drawLine(draw_pos.right(),
                          draw_pos.top() + borders.radius.top_right_y,
                          draw_pos.right(),
                          draw_pos.bottom() - borders.radius.bottom_right_y);
    }
    painter->restore();
}

void DocumentContainerPrivate::set_caption(const char *caption)
{
    m_caption = QString::fromUtf8(caption);
}

void DocumentContainerPrivate::set_base_url(const char *base_url)
{
    m_baseUrl = QString::fromUtf8(base_url);
}

void DocumentContainerPrivate::link(const std::shared_ptr<litehtml::document> &doc,
                                    const litehtml::element::ptr &el)
{
    // TODO
    qDebug(log) << "link";
    Q_UNUSED(doc)
    Q_UNUSED(el)
}

void DocumentContainerPrivate::on_anchor_click(const char *url, const litehtml::element::ptr &el)
{
    Q_UNUSED(el)
    if (!m_blockLinks && m_linkCallback)
        m_linkCallback(resolveUrl(QString::fromUtf8(url), m_baseUrl));
}

void DocumentContainerPrivate::on_mouse_event(const litehtml::element::ptr &el,
                                              litehtml::mouse_event event)
{
    Q_UNUSED(el)
    Q_UNUSED(event)
}

void DocumentContainerPrivate::set_cursor(const char *cursor)
{
    if (m_cursorCallback)
        m_cursorCallback(toQCursor(QString::fromUtf8(cursor)));
}

void DocumentContainerPrivate::transform_text(std::string &text, litehtml::text_transform tt)
{
    if (tt == litehtml::text_transform_none)
        return;
    QString str = QString::fromUtf8(text.c_str());
    switch (tt) {
    case litehtml::text_transform_uppercase:
        str = str.toUpper();
        break;
    case litehtml::text_transform_lowercase:
        str = str.toLower();
        break;
    case litehtml::text_transform_capitalize: {
        bool atWordStart = true;
        for (int i = 0; i < str.size(); ++i) {
            if (str.at(i).isSpace()) {
                atWordStart = true;
            } else if (atWordStart) {
                str[i] = str.at(i).toUpper();
                atWordStart = false;
            }
        }
        break;
    }
    case litehtml::text_transform_none:
        break;
    }
    text = str.toUtf8().constData();
}

void DocumentContainerPrivate::import_css(std::string &text,
                                          const std::string &url,
                                          std::string &baseurl)
{
    const QUrl actualUrl = resolveUrl(QString::fromStdString(url), QString::fromStdString(baseurl));
    const QString urlString = actualUrl.toString(QUrl::None);
    const int lastSlash = urlString.lastIndexOf('/');
    baseurl = urlString.left(lastSlash).toStdString();
    if (m_dataCallback)
        text = QString::fromUtf8(m_dataCallback(actualUrl)).toStdString();
}

void DocumentContainerPrivate::set_clip(const litehtml::position &pos,
                                        const litehtml::border_radiuses &bdr_radius)
{
    m_clips.push_back({pos, bdr_radius});
}

void DocumentContainerPrivate::del_clip()
{
    if (!m_clips.empty())
        m_clips.pop_back();
}

void DocumentContainerPrivate::get_viewport(litehtml::position &viewport) const
{
    viewport = {litehtml::pixel_t(m_clientRect.x()),
                litehtml::pixel_t(m_clientRect.y()),
                litehtml::pixel_t(m_clientRect.width()),
                litehtml::pixel_t(m_clientRect.height())};
}

std::shared_ptr<litehtml::element> DocumentContainerPrivate::create_element(
    const char *tag_name,
    const litehtml::string_map &attributes,
    const std::shared_ptr<litehtml::document> &doc)
{
    // TODO
    qDebug(log) << "create_element" << QString::fromUtf8(tag_name);
    Q_UNUSED(attributes)
    Q_UNUSED(doc)
    return {};
}

void DocumentContainerPrivate::get_media_features(litehtml::media_features &media) const
{
    media.type = mediaType;
#if QLITEHTML_LITEHTML_459_FIXED
    // Report the real viewport/screen so that responsive `@media` rules evaluate
    // correctly. Relies on the local litehtml flex fix (litehtml#459); without that
    // patch the Bootstrap grid (`.col-* { flex: 0 0 X%; max-width: X% }`) collapses.
    media.width = m_clientRect.width();
    media.height = m_clientRect.height();
    media.device_width = m_clientRect.width();
    media.device_height = m_clientRect.height();
    if (const QScreen *screen = QGuiApplication::primaryScreen()) {
        media.device_width = screen->geometry().width();
        media.device_height = screen->geometry().height();
    }
    media.color_index = 0;
#else
    // litehtml#459 not fixed: leave width/height at 0 so the desktop @media grid
    // (which collapses under the flex max-width bug) stays off and the page renders
    // as a readable full-width mobile-first stack.
#endif
    media.color = 8;
    media.monochrome = 0;
    media.resolution = m_paintDevice ? m_paintDevice->logicalDpiX() : 96;
}

void DocumentContainerPrivate::get_language(std::string &language, std::string &culture) const
{
    // TODO
    qDebug(log) << "get_language";
    Q_UNUSED(language)
    Q_UNUSED(culture)
}

void DocumentContainer::setPaintDevice(QPaintDevice *paintDevice)
{
    d->m_paintDevice = paintDevice;
}

void DocumentContainer::setScrollPosition(const QPoint &pos)
{
    d->m_scrollPosition = pos;
}

void DocumentContainer::setDocument(const QByteArray &data, DocumentContainerContext *context)
{
    d->m_pixmaps.clear();
    d->clearSelection();
    // `data` is always UTF-8 here (QString::toUtf8, or already decoded by
    // QLiteHtmlWidget::setHtml(QByteArray)). Tell litehtml so explicitly:
    //  - pass the byte length so embedded NULs are not truncated (const char*
    //    would cut the document at the first NUL);
    //  - mark the encoding utf-8 with certain confidence so litehtml does not
    //    re-sniff a (possibly stale) <meta charset> and decode the UTF-8 bytes
    //    a second time.
    d->m_document = litehtml::document::createFromString(
        litehtml::estring(std::string(data.constData(), static_cast<size_t>(data.size())),
                          litehtml::encoding::utf_8,
                          litehtml::confidence::certain),
        d.get(),
        context->d->masterCss.toUtf8().constData());
    d->buildIndex();
}

bool DocumentContainer::hasDocument() const
{
    return d->m_document.get();
}

void DocumentContainer::setBaseUrl(const QString &url)
{
    d->set_base_url(url.toUtf8().constData());
}

QString DocumentContainer::baseUrl() const
{
    return d->m_baseUrl;
}

void DocumentContainer::render(int width, int height)
{
    d->m_clientRect = {0, 0, width, height};
    if (!d->m_document)
        return;
#if QLITEHTML_LITEHTML_459_FIXED
    // Re-evaluate @media queries against the new viewport before layout. The first
    // media-feature sample happens at parse time with a still-zero viewport, and the
    // size also changes on every resize, so without this min-/max-width queries would
    // stay frozen at 0x0.
    d->m_document->media_changed();
#else
    // litehtml#459 not fixed: don't re-evaluate @media (old behaviour). Combined with
    // the 0 viewport in get_media_features this keeps responsive grids off.
#endif
    d->m_document->render(width);
    d->updateSelection();
}

void DocumentContainer::draw(QPainter *painter, const QRect &clip)
{
    // Defensively reset the clip stack so a clip leaked by an interrupted previous
    // draw pass (set_clip without a matching del_clip) cannot affect this frame.
    d->m_clips.clear();
    d->drawSelection(painter, clip);
    const QPoint pos = -d->m_scrollPosition;
    const litehtml::position clipRect(clip.x(), clip.y(), clip.width(), clip.height());
    d->m_document->draw(reinterpret_cast<litehtml::uint_ptr>(painter), pos.x(), pos.y(), &clipRect);
}

int DocumentContainer::documentWidth() const
{
    // width() is now a float (pixel_t); round up so the last fractional column and the
    // scrollbar range are not cut off.
    return int(std::ceil(d->m_document->width()));
}

int DocumentContainer::documentHeight() const
{
    return int(std::ceil(d->m_document->height()));
}

int DocumentContainer::anchorY(const QString &anchorName) const
{
    litehtml::element::ptr element = d->m_document->root()->select_one(
        QString("#%1").arg(anchorName).toStdString());
    if (!element) {
        element = d->m_document->root()->select_one(QString("[name=%1]").arg(anchorName).toStdString());
    }
    if (!element)
        return -1;
    while (element) {
        if (element->get_placement().y > 0)
            return element->get_placement().y;
        element = element->parent();
    }
    return 0;
}

static litehtml::media_type fromQt(const DocumentContainer::MediaType mt)
{
    using MT = DocumentContainer::MediaType;
    switch (mt)
    {
    case MT::None:
        return litehtml::media_type_unknown;
    case MT::All:
        return litehtml::media_type_all;
    case MT::Screen:
        return litehtml::media_type_screen;
    case MT::Print:
        return litehtml::media_type_print;
    // The following media types are deprecated in CSS and must match nothing.
    case MT::Braille:
    case MT::Embossed:
    case MT::Handheld:
    case MT::Projection:
    case MT::Speech:
    case MT::TTY:
    case MT::TV:
        return litehtml::media_type_first_deprecated;
    }
    Q_UNREACHABLE();
}

void DocumentContainer::setMediaType(MediaType mt)
{
    d->mediaType = fromQt(mt);
}

QVector<QRect> DocumentContainer::mousePressEvent(const QPoint &documentPos,
                                                  const QPoint &viewportPos,
                                                  Qt::MouseButton button)
{
    if (!d->m_document || button != Qt::LeftButton)
        return {};
    QVector<QRect> redrawRects;
    // selection
    if (d->m_selection.isValid())
        redrawRects.append(d->m_selection.boundingRect());
    d->clearSelection();
    d->m_selection.selectionStartDocumentPos = documentPos;
    d->m_selection.startElem = selection_element_at_point(d->m_document->root(),
                                                          documentPos,
                                                          viewportPos,
                                                          d->m_selection.mode);
    // post to litehtml
    litehtml::position::vector redrawBoxes;
    if (d->m_document->on_lbutton_down(
            documentPos.x(), documentPos.y(), viewportPos.x(), viewportPos.y(), redrawBoxes)) {
        for (const litehtml::position &box : redrawBoxes)
            redrawRects.append(toQRect(box));
    }
    return redrawRects;
}

QVector<QRect> DocumentContainer::mouseMoveEvent(const QPoint &documentPos,
                                                 const QPoint &viewportPos)
{
    if (!d->m_document)
        return {};
    QVector<QRect> redrawRects;
    // selection
    if (d->m_selection.isSelecting
        || (!d->m_selection.selectionStartDocumentPos.isNull()
            && (d->m_selection.selectionStartDocumentPos - documentPos).manhattanLength() >= kDragDistance
            && d->m_selection.startElem.element)) {
        const Selection::Element element = selection_element_at_point(d->m_document->root(),
                                                                      documentPos,
                                                                      viewportPos,
                                                                      d->m_selection.mode);
        if (element.element) {
            redrawRects.append(
                d->m_selection.boundingRect() /*.adjusted(-1, -1, +1, +1)*/); // redraw old selection area
            d->m_selection.endElem = element;
            d->updateSelection();
            redrawRects.append(d->m_selection.boundingRect());
        }
        d->m_selection.isSelecting = true;
    }
    litehtml::position::vector redrawBoxes;
    if (d->m_document->on_mouse_over(
            documentPos.x(), documentPos.y(), viewportPos.x(), viewportPos.y(), redrawBoxes)) {
        for (const litehtml::position &box : redrawBoxes)
            redrawRects.append(toQRect(box));
    }
    return redrawRects;
}

QVector<QRect> DocumentContainer::mouseReleaseEvent(const QPoint &documentPos,
                                                    const QPoint &viewportPos,
                                                    Qt::MouseButton button)
{
    if (!d->m_document || button != Qt::LeftButton)
        return {};
    QVector<QRect> redrawRects;
    // selection
    d->m_selection.isSelecting = false;
    d->m_selection.selectionStartDocumentPos = {};
    if (d->m_selection.isValid())
        d->m_blockLinks = true;
    else
        d->clearSelection();
    litehtml::position::vector redrawBoxes;
    if (d->m_document->on_lbutton_up(
            documentPos.x(), documentPos.y(), viewportPos.x(), viewportPos.y(), redrawBoxes)) {
        for (const litehtml::position &box : redrawBoxes)
            redrawRects.append(toQRect(box));
    }
    d->m_blockLinks = false;
    return redrawRects;
}

QVector<QRect> DocumentContainer::mouseDoubleClickEvent(const QPoint &documentPos,
                                                        const QPoint &viewportPos,
                                                        Qt::MouseButton button)
{
    if (!d->m_document || button != Qt::LeftButton)
        return {};
    QVector<QRect> redrawRects;
    d->clearSelection();
    d->m_selection.mode = Selection::Mode::Word;
    const Selection::Element element = selection_element_at_point(d->m_document->root(),
                                                                  documentPos,
                                                                  viewportPos,
                                                                  d->m_selection.mode);
    if (element.element) {
        d->m_selection.startElem = element;
        d->m_selection.endElem = d->m_selection.startElem;
        d->m_selection.isSelecting = true;
        d->updateSelection();
        if (d->m_selection.isValid())
            redrawRects.append(d->m_selection.boundingRect());
    } else {
        if (d->m_selection.isValid())
            redrawRects.append(d->m_selection.boundingRect());
        d->clearSelection();
    }
    return redrawRects;
}

QVector<QRect> DocumentContainer::leaveEvent()
{
    if (!d->m_document)
        return {};
    litehtml::position::vector redrawBoxes;
    if (d->m_document->on_mouse_leave(redrawBoxes)) {
        QVector<QRect> redrawRects;
        for (const litehtml::position &box : redrawBoxes)
            redrawRects.append(toQRect(box));
        return redrawRects;
    }
    return {};
}

QUrl DocumentContainer::linkAt(const QPoint &documentPos, const QPoint &viewportPos)
{
    if (!d->m_document)
        return {};
    const char *href = nullptr;
    deepest_child_at_point(d->m_document->root(),
                           documentPos,
                           viewportPos,
                           [&href](const litehtml::element::ptr &e) {
                               const litehtml::element::ptr parent = e->parent();
                               if (parent && parent->tag() == litehtml::_a_) {
                                   href = parent->get_attr("href");
                                   if (href)
                                       return true;
                               }
                               return false; /*continue*/
                           });
    if (href)
        return d->resolveUrl(QString::fromUtf8(href), d->m_baseUrl);
    return {};
}

QString DocumentContainer::caption() const
{
    return d->m_caption;
}

QString DocumentContainer::selectedText() const
{
    return d->m_selection.text;
}

void DocumentContainer::findText(const QString &text,
                                 QTextDocument::FindFlags flags,
                                 bool incremental,
                                 bool *wrapped,
                                 bool *success,
                                 QVector<QRect> *oldSelection,
                                 QVector<QRect> *newSelection)
{
    if (success)
        *success = false;
    if (oldSelection)
        oldSelection->clear();
    if (newSelection)
        newSelection->clear();
    if (!d->m_document)
        return;
    const bool backward = flags & QTextDocument::FindBackward;
    int startIndex = backward ? -1 : 0;
    if (d->m_selection.startElem.element && d->m_selection.endElem.element) { // selection
        // poor-man's incremental search starts at beginning of selection,
        // non-incremental at end (forward search) or beginning (backward search)
        Selection::Element start;
        Selection::Element end;
        std::tie(start, end) = getStartAndEnd(d->m_selection.startElem, d->m_selection.endElem);
        Selection::Element searchStart;
        if (incremental || backward) {
            if (start.index < 0) // fully selected
                searchStart = {firstLeaf(start.element, nullptr), 0, -1};
            else
                searchStart = start;
        } else {
            if (end.index < 0) // fully selected
                searchStart = {nextLeaf(end.element, nullptr), 0, -1};
            else
                searchStart = end;
        }
        const auto findInIndex = d->m_index.elementToIndex.find(searchStart.element);
        if (findInIndex == std::end(d->m_index.elementToIndex)) {
            qWarning() << "internal error: cannot find litehmtl element in index";
            return;
        }
        startIndex = findInIndex->second + searchStart.index;
        if (backward)
            --startIndex;
    }

    const auto fillXPos = [](const Selection::Element &e) {
        std::string ttext;
        e.element->get_text(ttext);
        const QString text = QString::fromStdString(ttext);
        const auto fontPtr = e.element->css().get_font();
        if (!fontPtr)
            return e;
        const QFont &font = toQFont(fontPtr);
        const QFontMetrics fm(font);
        return Selection::Element{e.element, e.index, fm.size(0, text.left(e.index)).width()};
    };

    QString term = QRegularExpression::escape(text);
    if (flags & QTextDocument::FindWholeWords)
        term = QString("\\b%1\\b").arg(term);
    const QRegularExpression::PatternOptions patternOptions
        = (flags & QTextDocument::FindCaseSensitively) ? QRegularExpression::NoPatternOption
                                                       : QRegularExpression::CaseInsensitiveOption;
    const QRegularExpression expression(term, patternOptions);

    int foundIndex = backward ? d->m_index.text.lastIndexOf(expression, startIndex)
                              : d->m_index.text.indexOf(expression, startIndex);
    if (foundIndex < 0) { // wrap
        foundIndex = backward ? d->m_index.text.lastIndexOf(expression)
                              : d->m_index.text.indexOf(expression);
        if (wrapped && foundIndex >= 0)
            *wrapped = true;
    }
    if (foundIndex >= 0) {
        const Index::Entry startEntry = d->m_index.findElement(foundIndex);
        const Index::Entry endEntry = d->m_index.findElement(foundIndex + text.size());
        if (!startEntry.second || !endEntry.second) {
            qWarning() << "internal error: search ended up with nullptr elements";
            return;
        }
        if (oldSelection)
            *oldSelection = d->m_selection.selection;
        d->clearSelection();
        d->m_selection.startElem = fillXPos({startEntry.second, foundIndex - startEntry.first, -1});
        d->m_selection.endElem = fillXPos(
            {endEntry.second, int(foundIndex + text.size() - endEntry.first), -1});
        d->updateSelection();
        if (newSelection)
            *newSelection = d->m_selection.selection;
        if (success)
            *success = true;
        return;
    }
    return;
}

void DocumentContainer::setDefaultFont(const QFont &font)
{
    d->m_defaultFont = font;
    d->m_defaultFontFamilyName = d->m_defaultFont.family().toUtf8();
    // Since font family name and size are read only once, when parsing html,
    // we need to trigger the reparse of this info.
    if (d->m_document && d->m_document->root()) {
        d->m_document->root()->refresh_styles();
        d->m_document->root()->compute_styles();
    }
}

QFont DocumentContainer::defaultFont() const
{
    return d->m_defaultFont;
}

void DocumentContainer::setAntialias(bool on)
{
    d->m_antialias = on;
}

bool DocumentContainer::antialias() const
{
    return d->m_antialias;
}

void DocumentContainer::setDataCallback(const DocumentContainer::DataCallback &callback)
{
    d->m_dataCallback = callback;
}

DocumentContainer::DataCallback DocumentContainer::dataCallback() const
{
    return d->m_dataCallback;
}

void DocumentContainer::setCursorCallback(const DocumentContainer::CursorCallback &callback)
{
    d->m_cursorCallback = callback;
}

void DocumentContainer::setLinkCallback(const DocumentContainer::LinkCallback &callback)
{
    d->m_linkCallback = callback;
}

void DocumentContainer::setPaletteCallback(const DocumentContainer::PaletteCallback &callback)
{
    d->m_paletteCallback = callback;
}

DocumentContainer::PaletteCallback DocumentContainer::paletteCallback() const
{
    return d->m_paletteCallback;
}

void DocumentContainer::setClipboardCallback(const DocumentContainer::ClipboardCallback &callback)
{
    d->m_clipboardCallback = callback;
}

static litehtml::element::ptr elementForY(int y, const litehtml::element::ptr &element)
{
    if (!element)
        return {};
    if (element->get_placement().y >= y)
        return element;
    for (const litehtml::element::ptr &child : element->children()) {
        litehtml::element::ptr result = elementForY(y, child);
        if (result)
            return result;
    }
    return {};
}

static litehtml::element::ptr elementForY(int y, const litehtml::document::ptr &document)
{
    if (!document)
        return {};

    return elementForY(y, document->root());
}

int DocumentContainer::withFixedElementPosition(int y, const std::function<void()> &action)
{
    const litehtml::element::ptr element = elementForY(y, d->m_document);
    action();
    if (element)
        return element->get_placement().y;
    return -1;
}

QPixmap DocumentContainerPrivate::getPixmap(const QString &imageUrl, const QString &baseUrl)
{
    const QUrl url = resolveUrl(imageUrl, baseUrl);
    if (!m_pixmaps.contains(url)) {
        qWarning(log) << "draw_background: pixmap not loaded for" << url;
        return {};
    }
    return m_pixmaps.value(url);
}

QString DocumentContainerPrivate::serifFont() const
{
    // TODO make configurable
    return {"Times New Roman"};
}

QString DocumentContainerPrivate::sansSerifFont() const
{
    // TODO make configurable
    return {"Arial"};
}

QString DocumentContainerPrivate::monospaceFont() const
{
    // TODO make configurable
    return {"Courier"};
}

QUrl DocumentContainerPrivate::resolveUrl(const QString &url, const QString &baseUrl) const
{
    // several cases:
    // full url: "https://foo.bar/blah.css"
    // relative path: "foo/bar.css"
    // server relative path: "/foo/bar.css"
    // net path: "//foo.bar/blah.css"
    // fragment only: "#foo-fragment"
    const QUrl qurl = QUrl::fromEncoded(url.toUtf8());
    if (qurl.scheme().isEmpty()) {
        if (url.startsWith('#')) // leave alone if just a fragment
            return qurl;
        const QUrl pageBaseUrl = QUrl(baseUrl.isEmpty() ? m_baseUrl : baseUrl);
        if (url.startsWith("//")) // net path
            return QUrl(pageBaseUrl.scheme() + ":" + url);
        QUrl serverUrl = QUrl(pageBaseUrl);
        serverUrl.setPath("");
        const QString actualBaseUrl = url.startsWith('/')
                                          ? serverUrl.toString(QUrl::FullyEncoded)
                                          : pageBaseUrl.toString(QUrl::FullyEncoded);
        QUrl resolvedUrl(actualBaseUrl + '/' + url);
        resolvedUrl.setPath(resolvedUrl.path(QUrl::FullyEncoded | QUrl::NormalizePathSegments), QUrl::TolerantMode);
        return resolvedUrl;
    }
    return qurl;
}

Index::Entry Index::findElement(int index) const
{
    const auto upper = std::upper_bound(std::begin(indexToElement),
                                        std::end(indexToElement),
                                        Entry{index, {}},
                                        [](const Entry &a, const Entry &b) {
                                            return a.first < b.first;
                                        });
    if (upper == std::begin(indexToElement)) // should not happen for index >= 0
        return {-1, {}};
    return *(upper - 1);
}

DocumentContainerContext::DocumentContainerContext()
    : d(new DocumentContainerContextPrivate)
{}

DocumentContainerContext::~DocumentContainerContext() = default;

void DocumentContainerContext::setMasterStyleSheet(const QString &css)
{
    d->masterCss = css;
}
