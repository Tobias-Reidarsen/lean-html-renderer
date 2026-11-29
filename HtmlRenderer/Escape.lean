/-
Copyright (c) 2026 Paul Butcher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HtmlRenderer.Dialect

@[expose] public section

namespace Html

/-- Escapes `&`, `<`, `>`, `"` -/
def escapeChar (c : Char) : String :=
  match c with
  | '&' => "&amp;" -- Must be first
  | '<' => "&lt;"
  | '>' => "&gt;"
  | '"' => "&quot;"
  | c    => String.singleton c

def escape (s : String) : String :=
  String.join (s.toList.map escapeChar)

def needsEscape (c : Char) : Bool := c == '&' || c == '<' || c == '>' || c == '"'

/-- `acc ++ escapeChar c`, without building the one-character string. -/
def escapeCharInto (acc : String) (c : Char) : String :=
  match c with
  | '&' => acc ++ "&amp;"
  | '<' => acc ++ "&lt;"
  | '>' => acc ++ "&gt;"
  | '"' => acc ++ "&quot;"
  | c => acc.push c

/-- What `escape` compiles to (`escape_eq_escapeFast`). `escape` allocates a string per
character; this returns a string with nothing to escape as it is, and otherwise builds the
result in one buffer. -/
def escapeFast (s : String) : String :=
  if s.foldl (fun found c => found || needsEscape c) false then s.foldl escapeCharInto "" else s

private theorem escapeCharInto_eq (acc : String) (c : Char) :
    escapeCharInto acc c = acc ++ escapeChar c := by
  unfold escapeCharInto escapeChar
  split <;> first | rfl | exact String.push_eq_append _

private theorem foldl_escapeCharInto (l : List Char) (acc : String) :
    l.foldl escapeCharInto acc = acc ++ String.join (l.map escapeChar) := by
  induction l generalizing acc with
  | nil => simp
  | cons c l ih =>
    rw [List.foldl_cons, ih, escapeCharInto_eq, List.map_cons, String.join_cons,
      String.append_assoc]

private theorem foldl_needsEscape (l : List Char) (found : Bool) :
    l.foldl (fun found c => found || needsEscape c) found = (found || l.any needsEscape) := by
  induction l generalizing found with
  | nil => simp
  | cons c l ih => rw [List.foldl_cons, ih, List.any_cons, Bool.or_assoc]

private theorem escapeChar_of_not_needsEscape {c : Char} (h : needsEscape c = false) :
    escapeChar c = String.singleton c := by
  unfold needsEscape at h
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
  unfold escapeChar
  split <;> simp_all

private theorem toList_join_map_escapeChar (l : List Char) (h : l.any needsEscape = false) :
    (String.join (l.map escapeChar)).toList = l := by
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [List.any_cons, Bool.or_eq_false_iff] at h
    rw [List.map_cons, String.join_cons, String.toList_append, ih h.2,
      escapeChar_of_not_needsEscape h.1, String.toList_singleton]
    rfl

@[csimp] theorem escape_eq_escapeFast : @escape = @escapeFast := by
  funext s
  unfold escape escapeFast
  rw [String.foldl_eq_foldl_toList, foldl_needsEscape, Bool.false_or]
  split
  · rw [String.foldl_eq_foldl_toList, foldl_escapeCharInto, String.empty_append]
  · rename_i h
    exact String.toList_injective (toList_join_map_escapeChar s.toList (by simpa using h))

/-- `acc ++ escape s`, written straight into `acc`. -/
def escapeInto (acc s : String) : String :=
  if s.foldl (fun found c => found || needsEscape c) false then s.foldl escapeCharInto acc
  else acc ++ s

theorem escapeInto_eq (acc s : String) : escapeInto acc s = acc ++ escape s := by
  unfold escapeInto escape
  rw [String.foldl_eq_foldl_toList, foldl_needsEscape, Bool.false_or]
  split
  · rw [String.foldl_eq_foldl_toList, foldl_escapeCharInto]
  · rename_i h
    rw [String.toList_injective (toList_join_map_escapeChar s.toList (by simpa using h))]

/-- Render one attribute as `name="escaped value"`, with a leading space
so callers can concatenate these directly after a tag name. -/
def renderAttr (name value : String) : String :=
  s!" {name}=\"{escape value}\""

/-- `acc ++ renderAttr name value`, written straight into `acc`. -/
def renderAttrInto (acc name value : String) : String :=
  (escapeInto (acc.push ' ' ++ name ++ "=\"") value).push '"'

theorem renderAttrInto_eq (acc name value : String) :
    renderAttrInto acc name value = acc ++ renderAttr name value := by
  simp [renderAttrInto, renderAttr, escapeInto_eq, String.push_eq_append, String.append_assoc]
  rfl

/-- Characters allowed to *begin* a sanitized attribute name: XML's
`NameStartChar` production, restricted to ASCII. -/
def isAttrNameStartChar (c : Char) : Bool :=
  c.isAlpha || c == '_' || c == ':'

/-- Characters allowed in a sanitized attribute name, adding to
`isAttrNameStartChar` the three that XML admits everywhere but first.
Between them these cover real-world names (`data-x`, `aria-label`,
`v-on:click`) while excluding anything (whitespace, `=`, `<`, `>`, quotes)
that would let a name break out of the tag it's rendered into. -/
def isAttrNameChar (c : Char) : Bool :=
  isAttrNameStartChar c || c.isDigit || c == '-' || c == '.'

def sanitizeAttrNameChar (c : Char) : Char :=
  if isAttrNameChar c then c else '_'

/-- Coerce an arbitrary string into a safe attribute name: every
disallowed character becomes `_`, and a further `_` is prepended unless
what's left already begins with an `isAttrNameStartChar`, which also
covers the empty string, giving `_`. Mirrors `escape`'s role for
attribute *values*: callers can pass untrusted strings as attribute
names (`renderRawAttrs`) and still get well-formed output. -/
def sanitizeAttrName (s : String) : String :=
  (if (s.map sanitizeAttrNameChar).toList.head?.any isAttrNameStartChar then "" else "_")
    ++ s.map sanitizeAttrNameChar

/-- Whether `sanitizeAttrName` leaves `s` as it is, found without allocating: every
character is an `isAttrNameChar` and the first an `isAttrNameStartChar`. The second fold's
state is 0 before the first character, then 1 or 2 as that character may or may not begin a
name. -/
def isAttrName (s : String) : Bool :=
  s.foldl (fun ok c => ok && isAttrNameChar c) true &&
    s.foldl (fun (state : UInt8) c =>
      if state == 0 then (if isAttrNameStartChar c then 1 else 2) else state) 0 == 1

/-- What `sanitizeAttrName` compiles to (`sanitizeAttrName_eq_sanitizeAttrNameFast`).
`sanitizeAttrName` maps the string twice and lists its characters; nearly every name is one
already and is returned as it is. -/
def sanitizeAttrNameFast (s : String) : String :=
  if isAttrName s then s else
    (if (s.map sanitizeAttrNameChar).toList.head?.any isAttrNameStartChar then "" else "_")
      ++ s.map sanitizeAttrNameChar

private theorem foldl_all (p : Char → Bool) (l : List Char) (ok : Bool) :
    l.foldl (fun ok c => ok && p c) ok = (ok && l.all p) := by
  induction l generalizing ok with
  | nil => simp
  | cons c l ih => rw [List.foldl_cons, ih, List.all_cons, Bool.and_assoc]

private theorem foldl_startState_of_ne_zero (l : List Char) {state : UInt8} (h : state ≠ 0) :
    l.foldl (fun (state : UInt8) c =>
      if state == 0 then (if isAttrNameStartChar c then 1 else 2) else state) state = state := by
  have hne : (state == 0) = false := by simpa using h
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [List.foldl_cons]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact ih

private theorem foldl_startState (l : List Char) :
    (l.foldl (fun (state : UInt8) c =>
      if state == 0 then (if isAttrNameStartChar c then 1 else 2) else state) 0 == 1)
      = l.head?.any isAttrNameStartChar := by
  cases l with
  | nil => rfl
  | cons c l =>
    rw [List.foldl_cons]
    simp only [beq_self_eq_true, ↓reduceIte]
    by_cases h : isAttrNameStartChar c
    · simp only [h, ↓reduceIte]
      rw [foldl_startState_of_ne_zero l (by decide)]
      simp [h]
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      rw [foldl_startState_of_ne_zero l (by decide)]
      simp [h]

private theorem map_sanitizeAttrNameChar_of_all {l : List Char}
    (h : l.all isAttrNameChar = true) : l.map sanitizeAttrNameChar = l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [List.map_cons, ih h.2]
    simp [sanitizeAttrNameChar, h.1]

@[csimp] theorem sanitizeAttrName_eq_sanitizeAttrNameFast :
    @sanitizeAttrName = @sanitizeAttrNameFast := by
  funext s
  unfold sanitizeAttrName sanitizeAttrNameFast
  by_cases h : isAttrName s = true
  · simp only [h, ↓reduceIte]
    unfold isAttrName at h
    rw [String.foldl_eq_foldl_toList, String.foldl_eq_foldl_toList, foldl_all, foldl_startState,
      Bool.true_and, Bool.and_eq_true] at h
    have hmap : s.map sanitizeAttrNameChar = s :=
      String.toList_injective (by rw [String.toList_map, map_sanitizeAttrNameChar_of_all h.1])
    simp only [hmap, h.2, ↓reduceIte, String.empty_append]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]

/-- One rendered attribute: a `name="value"` pair, or a bare boolean flag
(`name`, no value). Names and values are stored *unsanitized/unescaped*;
`AttrFragment.render` is the only place that happens. -/
inductive AttrFragment where
  | value (name val : String)
  | flag (name : String)

/-- An attribute list, in emission order. This is the payload of every
element of a `Node`, and it's what the tree *stores*: an `Attrs` value can't smuggle in an unescaped
`<`/`>`/`"` no matter what strings its fragments carry, because turning it
into a string always goes through `Attrs.render` below. Keeping the list
rather than its rendering is also what lets the dialect be chosen at
render time. -/
abbrev Attrs := List AttrFragment

/-- Render one fragment, sanitizing its name and escaping its value. XML
has no bare attributes, so a flag becomes `name="name"` there. -/
def AttrFragment.render (dialect : Dialect) : AttrFragment → String
  | .value name val => renderAttr (sanitizeAttrName name) val
  | .flag name =>
    match dialect with
    | .html5 => s!" {sanitizeAttrName name}"
    | .xhtml => renderAttr (sanitizeAttrName name) (sanitizeAttrName name)

def AttrFragment.name : AttrFragment → String
  | .value name _ | .flag name => name

/-- What makes two rendered attribute names duplicates. HTML parsers fold
ASCII case; XML doesn't, but folding in both dialects keeps one `Attrs`
value's attributes the same in either, and XHTML is often parsed as HTML. -/
def attrNameKey (name : String) : String := name.map Char.toLower

/-- What `attrNameKey` compiles to (`attrNameKey_eq_attrNameKeyFast`): a name with no
upper-case letter, as nearly every one is, is its own key. -/
def attrNameKeyFast (name : String) : String :=
  if name.foldl (fun ok c => ok && c.toLower == c) true then name else name.map Char.toLower

private theorem map_toLower_of_all {l : List Char}
    (h : l.all (fun c => c.toLower == c) = true) : l.map Char.toLower = l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [List.map_cons, ih h.2, beq_iff_eq.mp h.1]

@[csimp] theorem attrNameKey_eq_attrNameKeyFast : @attrNameKey = @attrNameKeyFast := by
  funext name
  unfold attrNameKey attrNameKeyFast
  split
  · rename_i h
    rw [String.foldl_eq_foldl_toList, foldl_all, Bool.true_and] at h
    exact String.toList_injective (by rw [String.toList_map, map_toLower_of_all h])
  · rfl

/-- Render an attribute list to a string. This is the single choke point
that makes any `Attrs` value safe to splice directly after a tag name.
Of fragments whose sanitized names collide, the first is kept, as an HTML
parser would, so typed attributes take precedence over `rawAttrs`. -/
def Attrs.render (attrs : Attrs) (dialect : Dialect := .html5) : String :=
  go [] attrs
where
  go (seen : List String) : Attrs → String
    | [] => ""
    | f :: rest =>
      let key := attrNameKey (sanitizeAttrName f.name)
      if key ∈ seen then go seen rest else f.render dialect ++ go (key :: seen) rest

/-- `acc ++ f.render dialect`, written straight into `acc`, given `f`'s sanitized name so
that it is worked out once per fragment. -/
def AttrFragment.renderInto (dialect : Dialect) (acc name : String) : AttrFragment → String
  | .value _ val => renderAttrInto acc name val
  | .flag _ =>
    match dialect with
    | .html5 => acc.push ' ' ++ name
    | .xhtml => renderAttrInto acc name name

theorem AttrFragment.renderInto_eq (dialect : Dialect) (acc : String) (f : AttrFragment) :
    f.renderInto dialect acc (sanitizeAttrName f.name) = acc ++ f.render dialect := by
  cases f <;> cases dialect <;>
    simp [AttrFragment.renderInto, AttrFragment.render, AttrFragment.name, renderAttrInto_eq,
      String.push_eq_append, String.append_assoc] <;> rfl

/-- `acc ++ Attrs.render.go dialect seen attrs`, written straight into `acc`:
`Attrs.render` builds a string per fragment and joins them from the right. -/
def Attrs.renderInto (dialect : Dialect) (seen : List String) (acc : String) : Attrs → String
  | [] => acc
  | f :: rest =>
    let name := sanitizeAttrName f.name
    let key := attrNameKey name
    if key ∈ seen then Attrs.renderInto dialect seen acc rest
    else Attrs.renderInto dialect (key :: seen) (f.renderInto dialect acc name) rest

theorem Attrs.renderInto_eq (dialect : Dialect) (seen : List String) (acc : String)
    (attrs : Attrs) :
    Attrs.renderInto dialect seen acc attrs = acc ++ Attrs.render.go dialect seen attrs := by
  induction attrs generalizing seen acc with
  | nil => simp [Attrs.renderInto, Attrs.render.go]
  | cons f rest ih =>
    simp only [Attrs.renderInto, Attrs.render.go]
    split
    · exact ih seen acc
    · rw [ih, AttrFragment.renderInto_eq, String.append_assoc]

/-- A single required `name="value"` attribute. -/
def reqAttr (name value : String) : Attrs := [.value name value]

/-- A single `name="value"` attribute when present, nothing otherwise. -/
def optAttr (name : String) : Option String → Attrs
  | none => []
  | some v => [.value name v]

/-- A single bare `name` flag when `true`, nothing otherwise. -/
def flagAttr (name : String) (b : Bool) : Attrs :=
  if b then [.flag name] else []

/-- Render arbitrary `(name, value)` pairs: values escaped, names sanitized
(see `sanitizeAttrName`) so a name containing e.g. a space or `"` can't
break out of the tag it's rendered into. -/
def renderRawAttrs (attrs : List (String × String)) (dialect : Dialect := .html5) : String :=
  Attrs.render (attrs.map fun (n, v) => .value n v) dialect

/-- `String.join` over a mapped list preserves "every character satisfies `P`",
given every individual mapped piece does. -/
private theorem join_map_safe {α : Type} {P : Char → Prop} (f : α → String) (l : List α)
    (h : ∀ x ∈ l, ∀ c ∈ (f x).toList, P c) : ∀ c ∈ (String.join (l.map f)).toList, P c := by
  intro c hc
  rw [String.toList_join] at hc
  simp only [List.mem_flatMap, List.mem_map] at hc
  obtain ⟨y, ⟨x, hxmem, hxeq⟩, hcy⟩ := hc
  exact h x hxmem c (hxeq ▸ hcy)

/-- Concatenation preserves "every character satisfies `P`". -/
private theorem append_safe {P : Char → Prop} {a b : String}
    (ha : ∀ c ∈ a.toList, P c) (hb : ∀ c ∈ b.toList, P c) : ∀ c ∈ (a ++ b).toList, P c := by
  intro c hc
  rw [String.toList_append, List.mem_append] at hc
  exact hc.elim (ha c) (hb c)

private def isDangerous (c : Char) : Bool := c == '<' || c == '>' || c == '"'

private theorem escapeChar_clean (c : Char) :
    ∀ c' ∈ (escapeChar c).toList, isDangerous c' = false := by
  unfold escapeChar
  split
  case h_1 => decide
  case h_2 => decide
  case h_3 => decide
  case h_4 => decide
  case h_5 =>
    intro c' hc'
    simp only [String.toList_singleton, List.mem_singleton] at hc'
    subst hc'
    unfold isDangerous
    simp_all

/-- **The XSS-relevant safety property:** `escape`'s output never contains a raw
(unescaped) `<`, `>`, or `"`. This is what makes double-quote-delimited,
escaped attribute values and escaped text content safe against markup
breakout, given a renderer that keeps the escaped value between its two
literal `"` delimiters. -/
theorem escape_safe (s : String) : ∀ c ∈ (escape s).toList, c ≠ '<' ∧ c ≠ '>' ∧ c ≠ '"' :=
  join_map_safe escapeChar s.toList fun c0 _ c hc => by
    have h := escapeChar_clean c0 c hc
    unfold isDangerous at h
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
    exact ⟨h.1.1, h.1.2, h.2⟩

private theorem map_sanitizeAttrNameChar_safe (s : String) :
    ∀ c ∈ (s.map sanitizeAttrNameChar).toList, isAttrNameChar c = true := by
  rw [String.toList_map]
  intro c hc
  obtain ⟨c', _, heq⟩ := List.mem_map.mp hc
  simp only [sanitizeAttrNameChar] at heq
  split at heq <;> subst heq <;> first | assumption | decide

/-- **The rawAttrs-name-relevant safety property:** `sanitizeAttrName`'s output
consists entirely of `isAttrNameChar` characters; no whitespace, `=`, `<`,
`>`, or quote can survive sanitization. This is what closes the `renderRawAttrs`
gap: an untrusted attribute name can no longer break out of the tag it's
rendered into (compare `escape_safe`, which gives the same guarantee for
attribute *values*). -/
theorem sanitizeAttrName_safe (s : String) :
    ∀ c ∈ (sanitizeAttrName s).toList, isAttrNameChar c = true := by
  unfold sanitizeAttrName
  refine append_safe ?_ (map_sanitizeAttrNameChar_safe s)
  split <;> decide

/-- `sanitizeAttrName`'s output is non-empty and starts with a character XML
admits as the first of a `Name`, which `sanitizeAttrName_safe` alone doesn't
give: a digit, `-`, and `.` are legal later in a name but not first. -/
theorem sanitizeAttrName_start (s : String) :
    (sanitizeAttrName s).toList.head?.any isAttrNameStartChar = true := by
  unfold sanitizeAttrName
  split
  · rename_i h; simpa using h
  · rw [String.toList_append]; rfl

/-- What `Attrs.render` guarantees about every name it emits: XML's `Name`
production, restricted to ASCII. HTML is laxer, so a name meeting this is
valid in both dialects. -/
structure IsAttrName (s : String) : Prop where
  start : s.toList.head?.any isAttrNameStartChar
  chars : ∀ c ∈ s.toList, isAttrNameChar c

theorem sanitizeAttrName_isAttrName (s : String) : IsAttrName (sanitizeAttrName s) :=
  ⟨sanitizeAttrName_start s, sanitizeAttrName_safe s⟩

/-- A run of attributes whose names have exactly the `attrNameKey`s `keys`,
each fresh where it's added; see `WellFormedAttrs`. -/
inductive AttrRun : Dialect → List String → String → Prop where
  | nil {d : Dialect} : AttrRun d [] ""
  | value {d : Dialect} {name value rest : String} {keys : List String}
      (hname : IsAttrName name) (hvalue : ∀ c ∈ value.toList, c ≠ '<' ∧ c ≠ '>' ∧ c ≠ '"')
      (hfresh : attrNameKey name ∉ keys) (hrest : AttrRun d keys rest) :
      AttrRun d (attrNameKey name :: keys) (" " ++ name ++ "=\"" ++ value ++ "\"" ++ rest)
  | flag {name rest : String} {keys : List String} (hname : IsAttrName name)
      (hfresh : attrNameKey name ∉ keys) (hrest : AttrRun .html5 keys rest) :
      AttrRun .html5 (attrNameKey name :: keys) (" " ++ name ++ rest)

/-- The shape of a rendered attribute string, stated independently of
`Attrs`: a concatenation of ` name="value"` pairs, each name an
`IsAttrName`, no two names duplicates, and no value carrying a raw `<`,
`>`, or `"`. Bare flags (` name`, no value) are admitted under `.html5`
only; there's deliberately no `.xhtml` case for them, so this predicate
holding at `.xhtml` *is* the statement that XML output gives every
attribute a value. -/
def WellFormedAttrs (d : Dialect) (s : String) : Prop := ∃ keys, AttrRun d keys s

private theorem isAttrNameChar_safe (c : Char) (h : isAttrNameChar c = true) :
    c ≠ '<' ∧ c ≠ '>' := by
  unfold isAttrNameChar isAttrNameStartChar at h
  constructor <;> (rintro rfl; simp_all)

private theorem renderAttr_sanitized_safe (name value : String) :
    ∀ c ∈ (renderAttr (sanitizeAttrName name) value).toList, c ≠ '<' ∧ c ≠ '>' := by
  have heq : renderAttr (sanitizeAttrName name) value
      = " " ++ sanitizeAttrName name ++ "=\"" ++ escape value ++ "\"" := rfl
  simp only [heq]
  refine append_safe (P := fun c => c ≠ '<' ∧ c ≠ '>')
    (append_safe (append_safe (append_safe (by decide)
      (fun c hc => isAttrNameChar_safe c (sanitizeAttrName_safe name c hc))) (by decide))
      (fun c hc => ⟨(escape_safe value c hc).1, (escape_safe value c hc).2.1⟩)) (by decide)

private theorem AttrFragment.render_safe (dialect : Dialect) (f : AttrFragment) :
    ∀ c ∈ (f.render dialect).toList, c ≠ '<' ∧ c ≠ '>' := by
  cases f with
  | value name val => exact renderAttr_sanitized_safe name val
  | flag name =>
    cases dialect with
    | html5 =>
      have heq : (AttrFragment.flag name).render .html5 = " " ++ sanitizeAttrName name := rfl
      simp only [heq]
      exact append_safe (by decide)
        (fun c hc => isAttrNameChar_safe c (sanitizeAttrName_safe name c hc))
    | xhtml => exact renderAttr_sanitized_safe name (sanitizeAttrName name)

private theorem Attrs.render_go_safe (dialect : Dialect) (seen : List String) (attrs : Attrs) :
    ∀ c ∈ (Attrs.render.go dialect seen attrs).toList, c ≠ '<' ∧ c ≠ '>' := by
  induction attrs generalizing seen with
  | nil => simp [Attrs.render.go]
  | cons f rest ih =>
    simp only [Attrs.render.go]
    split
    · exact ih seen
    · exact append_safe (AttrFragment.render_safe dialect f) (ih _)

/-- **The well-formedness-relevant safety property:** no matter what
fragments an `Attrs` value contains, `Attrs.render`'s output never contains
a raw `<` or `>`; every name goes through `sanitizeAttrName_safe`, every
value through `escape_safe`. -/
theorem Attrs.render_safe (attrs : Attrs) (dialect : Dialect := .html5) :
    ∀ c ∈ (Attrs.render attrs dialect).toList, c ≠ '<' ∧ c ≠ '>' :=
  Attrs.render_go_safe dialect [] attrs

/-- The keys `go` emits are all outside `seen`, which is what lets each
one be fresh where `AttrRun` adds it. -/
private theorem Attrs.render_go_run (dialect : Dialect) (seen : List String) (attrs : Attrs) :
    ∃ keys, AttrRun dialect keys (Attrs.render.go dialect seen attrs) ∧ ∀ k ∈ keys, k ∉ seen := by
  induction attrs generalizing seen with
  | nil => exact ⟨[], by simpa [Attrs.render.go] using AttrRun.nil, by simp⟩
  | cons f rest ih =>
    simp only [Attrs.render.go]
    split
    · exact ih seen
    · rename_i hseen
      obtain ⟨keys, hrun, hout⟩ := ih (attrNameKey (sanitizeAttrName f.name) :: seen)
      have hfresh : attrNameKey (sanitizeAttrName f.name) ∉ keys :=
        fun h => hout _ h List.mem_cons_self
      refine ⟨attrNameKey (sanitizeAttrName f.name) :: keys, ?_, ?_⟩
      · cases f with
        | value name val =>
          have heq : (AttrFragment.value name val).render dialect
              = " " ++ sanitizeAttrName name ++ "=\"" ++ escape val ++ "\"" := rfl
          rw [heq]
          exact .value (sanitizeAttrName_isAttrName name) (escape_safe val) hfresh hrun
        | flag name =>
          cases dialect with
          | html5 =>
            have heq : (AttrFragment.flag name).render .html5 = " " ++ sanitizeAttrName name := rfl
            rw [heq]
            exact .flag (sanitizeAttrName_isAttrName name) hfresh hrun
          | xhtml =>
            have heq : (AttrFragment.flag name).render .xhtml
                = " " ++ sanitizeAttrName name ++ "=\"" ++ escape (sanitizeAttrName name) ++ "\"" :=
              rfl
            rw [heq]
            exact .value (sanitizeAttrName_isAttrName name) (escape_safe (sanitizeAttrName name))
              hfresh hrun
      · intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact hseen
        · exact fun h => hout k hk (List.mem_cons_of_mem _ h)

/-- **The attribute-shape theorem:** every string `Attrs.render` produces is a
well-formed run of attributes for the dialect it was asked for. At `.xhtml`
this is the stronger claim, `WellFormedAttrs` having no bare flag there. -/
theorem Attrs.render_wellFormed (attrs : Attrs) (dialect : Dialect := .html5) :
    WellFormedAttrs dialect (Attrs.render attrs dialect) :=
  let ⟨keys, hrun, _⟩ := Attrs.render_go_run dialect [] attrs
  ⟨keys, hrun⟩

end Html
