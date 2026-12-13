/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.Combinatorics.Quiver.Cast

/-!
# Strict double categories

A strict double category on an object type `O` has two categories of edges on `O`, the
horizontal edges and the vertical edges, and a type of cells for every boundary
`(top, bottom, left, right)`:

```text
       p
  a ──────→ b
  │         │
  l         r
  │         │
  ↓         ↓
  c ──────→ d
       q
```

Cells paste horizontally (along a common vertical edge) and vertically (along a common
horizontal edge). Both pastings are strictly associative and unital, they satisfy the middle-four
interchange law, the identity cells are compatible with composition of edges, and the two
identity cells on an object agree.

The two edge categories are explicit arguments rather than instances, since they are two
category structures on the same type `O`. `TauCeti.StrictDoubleCategory.Edge`,
`TauCeti.StrictDoubleCategory.edgeId` and `TauCeti.StrictDoubleCategory.edgeComp` name the
morphisms, identities and composition of such an explicitly supplied category. Composition is
written in diagrammatic order throughout.

The cell types are indexed by their boundaries, so the unit and associativity laws relate cells
whose boundaries are only propositionally equal: for instance `𝟙 ≫ p` and `p`. These laws are
stated with `TauCeti.DoubleCategoryStruct.Cell.cast`, which changes the four boundary edges of a
cell along equalities, in the manner of `Quiver.Hom.cast`. `TauCeti.StrictDoubleCategory.edgeCast`
and `TauCeti.DoubleCategoryStruct.Cell.castObj` extend this transport to equalities of corner
objects, so double functors and double isomorphisms can be compared without heterogeneous
equalities. The file supplies the identity, composition and cancellation laws of both transports,
their comparisons with heterogeneous equality, and their interaction with both pastings and both
identity cells, so that the laws can be used by rewriting without manipulating heterogeneous
equalities.

## Main declarations

* `TauCeti.DoubleCategoryStruct`: boundary-indexed cells with identities and both pastings.
* `TauCeti.StrictDoubleCategory.edgeCast`: transport of an edge along equalities of its
  endpoints.
* `TauCeti.DoubleCategoryStruct.Cell.cast`: transport of a cell along equalities of its
  boundary edges.
* `TauCeti.DoubleCategoryStruct.Cell.castObj`: transport of a cell along equalities of its four
  corner objects and four boundary edges.
* `TauCeti.StrictDoubleCategory`: the laws of a strict double category, including
  `TauCeti.StrictDoubleCategory.interchange` and `TauCeti.StrictDoubleCategory.hId_id`.

## References

* C. Ehresmann, *Catégories structurées*, Annales scientifiques de l'École Normale Supérieure
  **80** (1963), 349–426.
* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; arXiv:2506.23651.

## Related formalizations

* The Geb project formalizes strict double categories in Lean as internal categories in `Cat`:
  https://github.com/anoma/geb/blob/main/geb-lean/GebLean/Utilities/DoubleCategory.lean.
  The boundary-indexed presentation in this file was developed independently of it, from the
  mathematical sources above.
-/

@[expose] public section

universe s u h v

namespace TauCeti

open CategoryTheory

namespace StrictDoubleCategory

/-- The morphisms `a ⟶ b` of an explicitly supplied category structure `C` on `O`. The edges of
a double category in one direction are the morphisms of such a category. -/
abbrev Edge {O : Type u} (C : Category.{h} O) (a b : O) : Type h :=
  @Quiver.Hom O C.toCategoryStruct.toQuiver a b

/-- The identity morphism of `a` in an explicitly supplied category structure `C`. -/
abbrev edgeId {O : Type u} (C : Category.{h} O) (a : O) : Edge C a a :=
  @CategoryStruct.id O C.toCategoryStruct a

/-- Composition in an explicitly supplied category structure `C`, in diagrammatic order. -/
abbrev edgeComp {O : Type u} (C : Category.{h} O) {a b c : O} (f : Edge C a b)
    (g : Edge C b c) : Edge C a c :=
  @CategoryStruct.comp O C.toCategoryStruct a b c f g

/-- Change the endpoints of an edge in an explicitly supplied category `C` along equalities. -/
abbrev edgeCast {O : Type u} (C : Category.{h} O) {a b a' b' : O} (ha : a = a') (hb : b = b')
    (f : Edge C a b) : Edge C a' b' :=
  @Quiver.Hom.cast O C.toCategoryStruct.toQuiver a b a' b' ha hb f

/-- Transporting an edge along reflexive endpoint equalities is the identity. -/
@[simp]
theorem edgeCast_rfl {O : Type u} (C : Category.{h} O) {a b : O} (f : Edge C a b) :
    edgeCast C rfl rfl f = f :=
  @Quiver.Hom.cast_rfl_rfl O C.toCategoryStruct.toQuiver a b f

/-- Transporting an identity edge along equalities of its endpoints yields the identity edge. -/
@[simp]
theorem edgeCast_edgeId {O : Type u} (C : Category.{h} O) {a a' : O} (ha : a = a') :
    edgeCast C ha ha (edgeId C a) = edgeId C a' := by
  subst ha
  rfl

/-- Transport of edges commutes with edge composition. -/
theorem edgeCast_edgeComp {O : Type u} (C : Category.{h} O) {a b c a' b' c' : O}
    (ha : a = a') (hb : b = b') (hc : c = c') (f : Edge C a b) (g : Edge C b c) :
    edgeCast C ha hc (edgeComp C f g) =
      edgeComp C (edgeCast C ha hb f) (edgeCast C hb hc g) := by
  subst ha hb hc
  rfl

/-- Move an endpoint transport of an edge across an equality using its inverse. -/
theorem edgeCast_eq_iff {O : Type u} (C : Category.{h} O) {a b a' b' : O}
    (ha : a = a') (hb : b = b') (f : Edge C a b) (g : Edge C a' b') :
    edgeCast C ha hb f = g ↔ f = edgeCast C ha.symm hb.symm g := by
  subst ha hb
  rfl

/-- Symmetric form of `edgeCast_eq_iff`. -/
theorem eq_edgeCast_iff {O : Type u} (C : Category.{h} O) {a b a' b' : O}
    (ha : a = a') (hb : b = b') (f : Edge C a b) (g : Edge C a' b') :
    g = edgeCast C ha hb f ↔ edgeCast C ha.symm hb.symm g = f := by
  subst ha hb
  rfl

/-- Equality with an endpoint transport of an edge characterizes heterogeneous equality. -/
theorem edgeCast_eq_iff_heq {O : Type u} (C : Category.{h} O) {a b a' b' : O}
    (ha : a = a') (hb : b = b') (f : Edge C a b) (g : Edge C a' b') :
    edgeCast C ha hb f = g ↔ f ≍ g :=
  @Quiver.Hom.cast_eq_iff_heq O C.toCategoryStruct.toQuiver a b a' b' ha hb f g

/-- Transport of edges along equalities of endpoints is injective. -/
@[simp]
theorem edgeCast_inj {O : Type u} (C : Category.{h} O) {a b a' b' : O}
    (ha : a = a') (hb : b = b') {f g : Edge C a b} :
    edgeCast C ha hb f = edgeCast C ha hb g ↔ f = g := by
  subst ha hb
  rfl

end StrictDoubleCategory

open StrictDoubleCategory

/-- The data of a double category on objects `O` with horizontal edge category `H` and vertical
edge category `V`: a type of cells for every boundary `(top, bottom, left, right)`, the identity
cells for both pastings, and the two pastings. -/
structure DoubleCategoryStruct (O : Type u) (H : Category.{h} O) (V : Category.{v} O) where
  /-- The cells with top `p`, bottom `q`, left `l` and right `r`. -/
  Cell : {a b c d : O} → Edge H a b → Edge H c d → Edge V a c → Edge V b d → Type s
  /-- The identity cell for horizontal pasting on a vertical edge `f`. -/
  hId : {a b : O} → (f : Edge V a b) → Cell (edgeId H a) (edgeId H b) f f
  /-- The identity cell for vertical pasting on a horizontal edge `f`. -/
  vId : {a b : O} → (f : Edge H a b) → Cell f f (edgeId V a) (edgeId V b)
  /-- Horizontal pasting of two cells along a common vertical edge, left to right. -/
  hComp : {a b c d e f : O} → {p : Edge H a b} → {q : Edge H b c} → {r : Edge H d e} →
    {t : Edge H e f} → {l : Edge V a d} → {m : Edge V b e} → {n : Edge V c f} →
    Cell p r l m → Cell q t m n → Cell (edgeComp H p q) (edgeComp H r t) l n
  /-- Vertical pasting of two cells along a common horizontal edge, top to bottom. -/
  vComp : {a b c d e f : O} → {p : Edge H a b} → {q : Edge H c d} → {r : Edge H e f} →
    {l : Edge V a c} → {m : Edge V b d} → {n : Edge V c e} → {t : Edge V d f} →
    Cell p q l m → Cell q r n t → Cell p r (edgeComp V l n) (edgeComp V m t)

namespace DoubleCategoryStruct

variable {O : Type u} {H : Category.{h} O} {V : Category.{v} O}
  {D : DoubleCategoryStruct.{s} O H V}

/-- Identifying endpoints and boundary edges identifies the corresponding cell types. -/
theorem cell_eq_of_heq {O : Type*} {H : Category O} {V : Category O}
    (E : DoubleCategoryStruct O H V)
    {a b c d a' b' c' d' : O} (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    {p : Edge H a b} {p' : Edge H a' b'} {q : Edge H c d} {q' : Edge H c' d'}
    {l : Edge V a c} {l' : Edge V a' c'} {r : Edge V b d} {r' : Edge V b' d'}
    (hp : p ≍ p') (hq : q ≍ q') (hl : l ≍ l') (hr : r ≍ r') :
    E.Cell p q l r = E.Cell p' q' l' r' := by
  subst ha hb hc hd
  cases eq_of_heq hp; cases eq_of_heq hq; cases eq_of_heq hl; cases eq_of_heq hr
  rfl

section Cast

variable {a b c d : O} {p p' p'' : Edge H a b} {q q' q'' : Edge H c d}
  {l l' l'' : Edge V a c} {r r' r'' : Edge V b d}

/-- Change the four boundary edges of a cell along equalities. -/
def _root_.TauCeti.DoubleCategoryStruct.Cell.cast
    (hp : p = p') (hq : q = q') (hl : l = l') (hr : r = r') (α : D.Cell p q l r) :
    D.Cell p' q' l' r' := by
  subst hp hq hl hr
  exact α

@[simp]
theorem _root_.TauCeti.DoubleCategoryStruct.Cell.cast_rfl (α : D.Cell p q l r) :
    α.cast rfl rfl rfl rfl = α :=
  rfl

@[simp]
theorem _root_.TauCeti.DoubleCategoryStruct.Cell.cast_cast
    (hp : p = p') (hq : q = q') (hl : l = l') (hr : r = r')
    (hp' : p' = p'') (hq' : q' = q'') (hl' : l' = l'') (hr' : r' = r'') (α : D.Cell p q l r) :
    (α.cast hp hq hl hr).cast hp' hq' hl' hr' =
      α.cast (hp.trans hp') (hq.trans hq') (hl.trans hl') (hr.trans hr') := by
  subst hp hq hl hr hp' hq' hl' hr'
  rfl

theorem _root_.TauCeti.DoubleCategoryStruct.Cell.cast_heq
    (hp : p = p') (hq : q = q') (hl : l = l') (hr : r = r')
    (α : D.Cell p q l r) : α.cast hp hq hl hr ≍ α := by
  subst hp hq hl hr
  rfl

/-- Two transports of the same cell have the same underlying cell, even when their
resulting boundaries differ. -/
theorem _root_.TauCeti.DoubleCategoryStruct.Cell.cast_heq_cast
    (hp : p = p') (hq : q = q') (hl : l = l') (hr : r = r')
    (hp' : p = p'') (hq' : q = q'') (hl' : l = l'') (hr' : r = r'')
    (α : D.Cell p q l r) : α.cast hp hq hl hr ≍ α.cast hp' hq' hl' hr' :=
  (Cell.cast_heq hp hq hl hr α).trans (Cell.cast_heq hp' hq' hl' hr' α).symm

theorem _root_.TauCeti.DoubleCategoryStruct.Cell.cast_eq_iff_heq
    (hp : p = p') (hq : q = q') (hl : l = l') (hr : r = r')
    (α : D.Cell p q l r) (β : D.Cell p' q' l' r') : α.cast hp hq hl hr = β ↔ α ≍ β := by
  subst hp hq hl hr
  exact heq_iff_eq.symm

theorem _root_.TauCeti.DoubleCategoryStruct.Cell.eq_cast_iff_heq
    (hp : p = p') (hq : q = q') (hl : l = l') (hr : r = r')
    (α : D.Cell p q l r) (β : D.Cell p' q' l' r') : β = α.cast hp hq hl hr ↔ β ≍ α := by
  subst hp hq hl hr
  exact heq_iff_eq.symm

/-- Move a boundary transport across an equality using its inverse, without introducing
heterogeneous equality in the statement. -/
theorem _root_.TauCeti.DoubleCategoryStruct.Cell.cast_eq_iff
    (hp : p = p') (hq : q = q') (hl : l = l') (hr : r = r')
    (α : D.Cell p q l r) (β : D.Cell p' q' l' r') :
    α.cast hp hq hl hr = β ↔ α = β.cast hp.symm hq.symm hl.symm hr.symm := by
  subst hp hq hl hr
  rfl

/-- Symmetric form of `Cell.cast_eq_iff`. -/
theorem _root_.TauCeti.DoubleCategoryStruct.Cell.eq_cast_iff
    (hp : p = p') (hq : q = q') (hl : l = l') (hr : r = r')
    (α : D.Cell p q l r) (β : D.Cell p' q' l' r') :
    β = α.cast hp hq hl hr ↔ β.cast hp.symm hq.symm hl.symm hr.symm = α := by
  subst hp hq hl hr
  rfl

/-- Transport of cells along equalities of boundaries is injective. -/
@[simp]
theorem Cell.cast_inj (hp : p = p') (hq : q = q') (hl : l = l') (hr : r = r')
    {α β : D.Cell p q l r} : α.cast hp hq hl hr = β.cast hp hq hl hr ↔ α = β := by
  subst hp hq hl hr
  rfl

theorem Cell.cast_injective (hp : p = p') (hq : q = q') (hl : l = l') (hr : r = r') :
    Function.Injective (Cell.cast (D := D) hp hq hl hr) :=
  fun _ _ ↦ (Cell.cast_inj hp hq hl hr).1

end Cast

section CastObj

/-- Change all four corner objects and all four boundary edges of a cell along equalities. -/
def _root_.TauCeti.DoubleCategoryStruct.Cell.castObj
    {a b c d a' b' c' d' : O}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    {p : Edge H a b} {p' : Edge H a' b'} {q : Edge H c d} {q' : Edge H c' d'}
    {l : Edge V a c} {l' : Edge V a' c'} {r : Edge V b d} {r' : Edge V b' d'}
    (hp : edgeCast H ha hb p = p') (hq : edgeCast H hc hd q = q')
    (hl : edgeCast V ha hc l = l') (hr : edgeCast V hb hd r = r')
    (α : D.Cell p q l r) : D.Cell p' q' l' r' := by
  subst ha hb hc hd hp hq hl hr
  exact α

/-- Transporting along reflexive corner equalities reduces to `Cell.cast`. -/
@[simp]
theorem _root_.TauCeti.DoubleCategoryStruct.Cell.castObj_rfl_obj
    {a b c d : O} {p p' : Edge H a b} {q q' : Edge H c d}
    {l l' : Edge V a c} {r r' : Edge V b d}
    (hp : edgeCast H rfl rfl p = p') (hq : edgeCast H rfl rfl q = q')
    (hl : edgeCast V rfl rfl l = l') (hr : edgeCast V rfl rfl r = r')
    (α : D.Cell p q l r) :
    α.castObj (rfl : a = a) (rfl : b = b) (rfl : c = c) (rfl : d = d) hp hq hl hr =
      α.cast ((edgeCast_rfl H p).symm.trans hp) ((edgeCast_rfl H q).symm.trans hq)
        ((edgeCast_rfl V l).symm.trans hl) ((edgeCast_rfl V r).symm.trans hr) := by
  cases (edgeCast_rfl H p).symm.trans hp
  cases (edgeCast_rfl H q).symm.trans hq
  cases (edgeCast_rfl V l).symm.trans hl
  cases (edgeCast_rfl V r).symm.trans hr
  rfl

/-- Composing two corner-and-boundary transports combines the corner and boundary equalities. -/
@[simp]
theorem _root_.TauCeti.DoubleCategoryStruct.Cell.castObj_castObj
    {a b c d a' b' c' d' a'' b'' c'' d'' : O}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    (ha' : a' = a'') (hb' : b' = b'') (hc' : c' = c'') (hd' : d' = d'')
    {p : Edge H a b} {p' : Edge H a' b'} {p'' : Edge H a'' b''}
    {q : Edge H c d} {q' : Edge H c' d'} {q'' : Edge H c'' d''}
    {l : Edge V a c} {l' : Edge V a' c'} {l'' : Edge V a'' c''}
    {r : Edge V b d} {r' : Edge V b' d'} {r'' : Edge V b'' d''}
    (hp : edgeCast H ha hb p = p') (hq : edgeCast H hc hd q = q')
    (hl : edgeCast V ha hc l = l') (hr : edgeCast V hb hd r = r')
    (hp' : edgeCast H ha' hb' p' = p'') (hq' : edgeCast H hc' hd' q' = q'')
    (hl' : edgeCast V ha' hc' l' = l'') (hr' : edgeCast V hb' hd' r' = r'')
    (α : D.Cell p q l r) :
    (α.castObj ha hb hc hd hp hq hl hr).castObj ha' hb' hc' hd' hp' hq' hl' hr' =
      α.castObj (ha.trans ha') (hb.trans hb') (hc.trans hc') (hd.trans hd')
        (by subst ha hb ha' hb' hp hp'; rfl)
        (by subst hc hd hc' hd' hq hq'; rfl)
        (by subst ha hc ha' hc' hl hl'; rfl)
        (by subst hb hd hb' hd' hr hr'; rfl) := by
  subst ha hb hc hd ha' hb' hc' hd' hp hq hl hr hp' hq' hl' hr'
  rfl

/-- Fixed-corner transport after corner-and-boundary transport combines the boundary
equalities. -/
@[simp]
theorem _root_.TauCeti.DoubleCategoryStruct.Cell.cast_castObj
    {a b c d a' b' c' d' : O}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    {p : Edge H a b} {p' p'' : Edge H a' b'} {q : Edge H c d} {q' q'' : Edge H c' d'}
    {l : Edge V a c} {l' l'' : Edge V a' c'} {r : Edge V b d} {r' r'' : Edge V b' d'}
    (hp : edgeCast H ha hb p = p') (hq : edgeCast H hc hd q = q')
    (hl : edgeCast V ha hc l = l') (hr : edgeCast V hb hd r = r')
    (hp' : p' = p'') (hq' : q' = q'') (hl' : l' = l'') (hr' : r' = r'')
    (α : D.Cell p q l r) :
    (α.castObj ha hb hc hd hp hq hl hr).cast hp' hq' hl' hr' =
      α.castObj ha hb hc hd (hp.trans hp') (hq.trans hq') (hl.trans hl') (hr.trans hr') := by
  subst ha hb hc hd hp hq hl hr hp' hq' hl' hr'
  rfl

/-- Corner-and-boundary transport after fixed-corner transport combines the boundary
equalities. -/
@[simp]
theorem _root_.TauCeti.DoubleCategoryStruct.Cell.castObj_cast
    {a b c d a' b' c' d' : O}
    {p p' : Edge H a b} {p'' : Edge H a' b'} {q q' : Edge H c d} {q'' : Edge H c' d'}
    {l l' : Edge V a c} {l'' : Edge V a' c'} {r r' : Edge V b d} {r'' : Edge V b' d'}
    (hp : p = p') (hq : q = q') (hl : l = l') (hr : r = r')
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    (hp' : edgeCast H ha hb p' = p'') (hq' : edgeCast H hc hd q' = q'')
    (hl' : edgeCast V ha hc l' = l'') (hr' : edgeCast V hb hd r' = r'')
    (α : D.Cell p q l r) :
    (α.cast hp hq hl hr).castObj ha hb hc hd hp' hq' hl' hr' =
      α.castObj ha hb hc hd (by rw [hp, hp']) (by rw [hq, hq']) (by rw [hl, hl'])
        (by rw [hr, hr']) := by
  subst hp hq hl hr ha hb hc hd hp' hq' hl' hr'
  rfl

/-- Corner-and-boundary transport does not change the underlying cell. -/
theorem _root_.TauCeti.DoubleCategoryStruct.Cell.castObj_heq
    {a b c d a' b' c' d' : O}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    {p : Edge H a b} {p' : Edge H a' b'} {q : Edge H c d} {q' : Edge H c' d'}
    {l : Edge V a c} {l' : Edge V a' c'} {r : Edge V b d} {r' : Edge V b' d'}
    (hp : edgeCast H ha hb p = p') (hq : edgeCast H hc hd q = q')
    (hl : edgeCast V ha hc l = l') (hr : edgeCast V hb hd r = r')
    (α : D.Cell p q l r) :
    α.castObj ha hb hc hd hp hq hl hr ≍ α := by
  subst ha hb hc hd hp hq hl hr
  rfl

/-- Two corner-and-boundary transports of the same cell are heterogeneously equal. -/
theorem _root_.TauCeti.DoubleCategoryStruct.Cell.castObj_heq_castObj
    {a b c d a' b' c' d' a'' b'' c'' d'' : O}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    (ha' : a = a'') (hb' : b = b'') (hc' : c = c'') (hd' : d = d'')
    {p : Edge H a b} {p' : Edge H a' b'} {p'' : Edge H a'' b''}
    {q : Edge H c d} {q' : Edge H c' d'} {q'' : Edge H c'' d''}
    {l : Edge V a c} {l' : Edge V a' c'} {l'' : Edge V a'' c''}
    {r : Edge V b d} {r' : Edge V b' d'} {r'' : Edge V b'' d''}
    (hp : edgeCast H ha hb p = p') (hq : edgeCast H hc hd q = q')
    (hl : edgeCast V ha hc l = l') (hr : edgeCast V hb hd r = r')
    (hp' : edgeCast H ha' hb' p = p'') (hq' : edgeCast H hc' hd' q = q'')
    (hl' : edgeCast V ha' hc' l = l'') (hr' : edgeCast V hb' hd' r = r'')
    (α : D.Cell p q l r) :
    α.castObj ha hb hc hd hp hq hl hr ≍ α.castObj ha' hb' hc' hd' hp' hq' hl' hr' :=
  (Cell.castObj_heq ha hb hc hd hp hq hl hr α).trans
    (Cell.castObj_heq ha' hb' hc' hd' hp' hq' hl' hr' α).symm

/-- Equality with a corner-and-boundary transport characterizes heterogeneous equality. -/
theorem _root_.TauCeti.DoubleCategoryStruct.Cell.castObj_eq_iff_heq
    {a b c d a' b' c' d' : O}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    {p : Edge H a b} {p' : Edge H a' b'} {q : Edge H c d} {q' : Edge H c' d'}
    {l : Edge V a c} {l' : Edge V a' c'} {r : Edge V b d} {r' : Edge V b' d'}
    (hp : edgeCast H ha hb p = p') (hq : edgeCast H hc hd q = q')
    (hl : edgeCast V ha hc l = l') (hr : edgeCast V hb hd r = r')
    (α : D.Cell p q l r) (β : D.Cell p' q' l' r') :
    α.castObj ha hb hc hd hp hq hl hr = β ↔ α ≍ β := by
  subst ha hb hc hd hp hq hl hr
  exact heq_iff_eq.symm

/-- Symmetric form of `Cell.castObj_eq_iff_heq`. -/
theorem _root_.TauCeti.DoubleCategoryStruct.Cell.eq_castObj_iff_heq
    {a b c d a' b' c' d' : O}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    {p : Edge H a b} {p' : Edge H a' b'} {q : Edge H c d} {q' : Edge H c' d'}
    {l : Edge V a c} {l' : Edge V a' c'} {r : Edge V b d} {r' : Edge V b' d'}
    (hp : edgeCast H ha hb p = p') (hq : edgeCast H hc hd q = q')
    (hl : edgeCast V ha hc l = l') (hr : edgeCast V hb hd r = r')
    (α : D.Cell p q l r) (β : D.Cell p' q' l' r') :
    β = α.castObj ha hb hc hd hp hq hl hr ↔ β ≍ α := by
  subst ha hb hc hd hp hq hl hr
  exact heq_iff_eq.symm

/-- Move a corner-and-boundary transport across an equality using its inverse. -/
theorem _root_.TauCeti.DoubleCategoryStruct.Cell.castObj_eq_iff
    {a b c d a' b' c' d' : O}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    {p : Edge H a b} {p' : Edge H a' b'} {q : Edge H c d} {q' : Edge H c' d'}
    {l : Edge V a c} {l' : Edge V a' c'} {r : Edge V b d} {r' : Edge V b' d'}
    (hp : edgeCast H ha hb p = p') (hq : edgeCast H hc hd q = q')
    (hl : edgeCast V ha hc l = l') (hr : edgeCast V hb hd r = r')
    (α : D.Cell p q l r) (β : D.Cell p' q' l' r') :
    α.castObj ha hb hc hd hp hq hl hr = β ↔
      α = β.castObj ha.symm hb.symm hc.symm hd.symm
        ((edgeCast_eq_iff H ha hb p p').1 hp).symm
        ((edgeCast_eq_iff H hc hd q q').1 hq).symm
        ((edgeCast_eq_iff V ha hc l l').1 hl).symm
        ((edgeCast_eq_iff V hb hd r r').1 hr).symm := by
  subst ha hb hc hd hp hq hl hr
  rfl

/-- Symmetric form of `Cell.castObj_eq_iff`. -/
theorem _root_.TauCeti.DoubleCategoryStruct.Cell.eq_castObj_iff
    {a b c d a' b' c' d' : O}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    {p : Edge H a b} {p' : Edge H a' b'} {q : Edge H c d} {q' : Edge H c' d'}
    {l : Edge V a c} {l' : Edge V a' c'} {r : Edge V b d} {r' : Edge V b' d'}
    (hp : edgeCast H ha hb p = p') (hq : edgeCast H hc hd q = q')
    (hl : edgeCast V ha hc l = l') (hr : edgeCast V hb hd r = r')
    (α : D.Cell p q l r) (β : D.Cell p' q' l' r') :
    β = α.castObj ha hb hc hd hp hq hl hr ↔
      β.castObj ha.symm hb.symm hc.symm hd.symm
        ((edgeCast_eq_iff H ha hb p p').1 hp).symm
        ((edgeCast_eq_iff H hc hd q q').1 hq).symm
        ((edgeCast_eq_iff V ha hc l l').1 hl).symm
        ((edgeCast_eq_iff V hb hd r r').1 hr).symm = α := by
  subst ha hb hc hd hp hq hl hr
  rfl

/-- Corner-and-boundary transport of cells is injective. -/
@[simp]
theorem _root_.TauCeti.DoubleCategoryStruct.Cell.castObj_inj
    {a b c d a' b' c' d' : O}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    {p : Edge H a b} {p' : Edge H a' b'} {q : Edge H c d} {q' : Edge H c' d'}
    {l : Edge V a c} {l' : Edge V a' c'} {r : Edge V b d} {r' : Edge V b' d'}
    (hp : edgeCast H ha hb p = p') (hq : edgeCast H hc hd q = q')
    (hl : edgeCast V ha hc l = l') (hr : edgeCast V hb hd r = r')
    {α β : D.Cell p q l r} :
    α.castObj ha hb hc hd hp hq hl hr = β.castObj ha hb hc hd hp hq hl hr ↔ α = β := by
  subst ha hb hc hd hp hq hl hr
  rfl

theorem _root_.TauCeti.DoubleCategoryStruct.Cell.castObj_injective
    {a b c d a' b' c' d' : O}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    {p : Edge H a b} {p' : Edge H a' b'} {q : Edge H c d} {q' : Edge H c' d'}
    {l : Edge V a c} {l' : Edge V a' c'} {r : Edge V b d} {r' : Edge V b' d'}
    (hp : edgeCast H ha hb p = p') (hq : edgeCast H hc hd q = q')
    (hl : edgeCast V ha hc l = l') (hr : edgeCast V hb hd r = r') :
    Function.Injective (Cell.castObj (D := D) ha hb hc hd hp hq hl hr) :=
  fun _ _ ↦ (Cell.castObj_inj ha hb hc hd hp hq hl hr).1

end CastObj

section Pasting

variable {a b c d e f : O}

/-- Transport commutes with horizontal pasting: transporting both cells, with the same equality
on their common vertical edge, transports the pasted cell. -/
@[simp]
theorem hComp_cast_cast {p p' : Edge H a b} {q q' : Edge H b c} {r r' : Edge H d e}
    {t t' : Edge H e f} {l l' : Edge V a d} {m m' : Edge V b e} {n n' : Edge V c f}
    (hp : p = p') (hq : q = q') (hr : r = r') (ht : t = t') (hl : l = l') (hm : m = m')
    (hn : n = n') (α : D.Cell p r l m) (β : D.Cell q t m n) :
    D.hComp (α.cast hp hr hl hm) (β.cast hq ht hm hn) =
      (D.hComp α β).cast (by rw [hp, hq]) (by rw [hr, ht]) hl hn := by
  subst hp hq hr ht hl hm hn
  rfl

/-- Horizontal pasting respects identification of all object endpoints, boundaries and
cells. -/
theorem hComp_heq {a b c d e f a' b' c' d' e' f' : O}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') (he : e = e') (hf : f = f')
    {p : Edge H a b} {p' : Edge H a' b'} {q : Edge H b c} {q' : Edge H b' c'}
    {r : Edge H d e} {r' : Edge H d' e'} {t : Edge H e f} {t' : Edge H e' f'}
    {l : Edge V a d} {l' : Edge V a' d'} {m : Edge V b e} {m' : Edge V b' e'}
    {n : Edge V c f} {n' : Edge V c' f'}
    (hp : p ≍ p') (hq : q ≍ q') (hr : r ≍ r') (ht : t ≍ t')
    (hl : l ≍ l') (hm : m ≍ m') (hn : n ≍ n')
    {α : D.Cell p r l m} {α' : D.Cell p' r' l' m'}
    {β : D.Cell q t m n} {β' : D.Cell q' t' m' n'} (hα : α ≍ α') (hβ : β ≍ β') :
    D.hComp α β ≍ D.hComp α' β' := by
  subst ha hb hc hd he hf
  cases eq_of_heq hp; cases eq_of_heq hq; cases eq_of_heq hr; cases eq_of_heq ht
  cases eq_of_heq hl; cases eq_of_heq hm; cases eq_of_heq hn
  cases eq_of_heq hα; cases eq_of_heq hβ
  rfl

/-- Transporting the left factor of a horizontal pasting, away from the common edge. -/
@[simp]
theorem hComp_cast_left {p p' : Edge H a b} {q : Edge H b c} {r r' : Edge H d e}
    {t : Edge H e f} {l l' : Edge V a d} {m : Edge V b e} {n : Edge V c f}
    (hp : p = p') (hr : r = r') (hl : l = l') (α : D.Cell p r l m) (β : D.Cell q t m n) :
    D.hComp (α.cast hp hr hl rfl) β =
      (D.hComp α β).cast (by rw [hp]) (by rw [hr]) hl rfl := by
  subst hp hr hl
  rfl

/-- Transporting the right factor of a horizontal pasting, away from the common edge. -/
@[simp]
theorem hComp_cast_right {p : Edge H a b} {q q' : Edge H b c} {r : Edge H d e}
    {t t' : Edge H e f} {l : Edge V a d} {m : Edge V b e} {n n' : Edge V c f}
    (hq : q = q') (ht : t = t') (hn : n = n') (α : D.Cell p r l m) (β : D.Cell q t m n) :
    D.hComp α (β.cast hq ht rfl hn) =
      (D.hComp α β).cast (by rw [hq]) (by rw [ht]) rfl hn := by
  subst hq ht hn
  rfl

/-- Transport commutes with vertical pasting: transporting both cells, with the same equality
on their common horizontal edge, transports the pasted cell. -/
@[simp]
theorem vComp_cast_cast {p p' : Edge H a b} {q q' : Edge H c d} {r r' : Edge H e f}
    {l l' : Edge V a c} {m m' : Edge V b d} {n n' : Edge V c e} {t t' : Edge V d f}
    (hp : p = p') (hq : q = q') (hr : r = r') (hl : l = l') (hm : m = m') (hn : n = n')
    (ht : t = t') (α : D.Cell p q l m) (β : D.Cell q r n t) :
    D.vComp (α.cast hp hq hl hm) (β.cast hq hr hn ht) =
      (D.vComp α β).cast hp hr (by rw [hl, hn]) (by rw [hm, ht]) := by
  subst hp hq hr hl hm hn ht
  rfl

/-- Vertical pasting respects identification of all object endpoints, boundaries and
cells. -/
theorem vComp_heq {a b c d e f a' b' c' d' e' f' : O}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') (he : e = e') (hf : f = f')
    {p : Edge H a b} {p' : Edge H a' b'} {q : Edge H c d} {q' : Edge H c' d'}
    {r : Edge H e f} {r' : Edge H e' f'} {l : Edge V a c} {l' : Edge V a' c'}
    {m : Edge V b d} {m' : Edge V b' d'} {n : Edge V c e} {n' : Edge V c' e'}
    {t : Edge V d f} {t' : Edge V d' f'}
    (hp : p ≍ p') (hq : q ≍ q') (hr : r ≍ r') (hl : l ≍ l')
    (hm : m ≍ m') (hn : n ≍ n') (ht : t ≍ t')
    {α : D.Cell p q l m} {α' : D.Cell p' q' l' m'}
    {β : D.Cell q r n t} {β' : D.Cell q' r' n' t'} (hα : α ≍ α') (hβ : β ≍ β') :
    D.vComp α β ≍ D.vComp α' β' := by
  subst ha hb hc hd he hf
  cases eq_of_heq hp; cases eq_of_heq hq; cases eq_of_heq hr
  cases eq_of_heq hl; cases eq_of_heq hm; cases eq_of_heq hn; cases eq_of_heq ht
  cases eq_of_heq hα; cases eq_of_heq hβ
  rfl

/-- Transporting the upper factor of a vertical pasting, away from the common edge. -/
@[simp]
theorem vComp_cast_top {p p' : Edge H a b} {q : Edge H c d} {r : Edge H e f}
    {l l' : Edge V a c} {m m' : Edge V b d} {n : Edge V c e} {t : Edge V d f}
    (hp : p = p') (hl : l = l') (hm : m = m') (α : D.Cell p q l m) (β : D.Cell q r n t) :
    D.vComp (α.cast hp rfl hl hm) β =
      (D.vComp α β).cast hp rfl (by rw [hl]) (by rw [hm]) := by
  subst hp hl hm
  rfl

/-- Transporting the lower factor of a vertical pasting, away from the common edge. -/
@[simp]
theorem vComp_cast_bottom {p : Edge H a b} {q : Edge H c d} {r r' : Edge H e f}
    {l : Edge V a c} {m : Edge V b d} {n n' : Edge V c e} {t t' : Edge V d f}
    (hr : r = r') (hn : n = n') (ht : t = t') (α : D.Cell p q l m) (β : D.Cell q r n t) :
    D.vComp α (β.cast rfl hr hn ht) =
      (D.vComp α β).cast rfl hr (by rw [hn]) (by rw [ht]) := by
  subst hr hn ht
  rfl

/-- The horizontal identity cell on a vertical edge depends on that edge only through
equality. -/
@[simp]
theorem cast_hId {f f' : Edge V a b} (hf : f = f') :
    (D.hId f).cast rfl rfl hf hf = D.hId f' := by
  subst hf
  rfl

/-- The vertical identity cell on a horizontal edge depends on that edge only through
equality. -/
@[simp]
theorem cast_vId {f f' : Edge H a b} (hf : f = f') :
    (D.vId f).cast hf hf rfl rfl = D.vId f' := by
  subst hf
  rfl

/-- Horizontal identity cells respect heterogeneous boundary equality,
including equality of their object endpoints. -/
theorem hId_congr_heq (D : DoubleCategoryStruct.{s} O H V)
    {a b : O} (l : Edge V a b) :
    ∀ {a' b' : O}, a' = a → b' = b →
    ∀ {l' : Edge V a' b'}, l' ≍ l → D.hId l' ≍ D.hId l := by
  rintro _ _ rfl rfl _ rfl
  rfl

/-- Vertical identity cells respect heterogeneous boundary equality,
including equality of their object endpoints. -/
theorem vId_congr_heq (D : DoubleCategoryStruct.{s} O H V)
    {a b : O} (p : Edge H a b) :
    ∀ {a' b' : O}, a' = a → b' = b →
    ∀ {p' : Edge H a' b'}, p' ≍ p → D.vId p' ≍ D.vId p := by
  rintro _ _ rfl rfl _ rfl
  rfl

/-- Corner-and-boundary transport commutes with horizontal pasting. -/
@[simp]
theorem hComp_castObj_castObj {a b c d e f a' b' c' d' e' f' : O}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') (he : e = e') (hf : f = f')
    {p : Edge H a b} {p' : Edge H a' b'} {q : Edge H b c} {q' : Edge H b' c'}
    {r : Edge H d e} {r' : Edge H d' e'} {t : Edge H e f} {t' : Edge H e' f'}
    {l : Edge V a d} {l' : Edge V a' d'} {m : Edge V b e} {m' : Edge V b' e'}
    {n : Edge V c f} {n' : Edge V c' f'}
    (hp : edgeCast H ha hb p = p') (hq : edgeCast H hb hc q = q')
    (hr : edgeCast H hd he r = r') (ht : edgeCast H he hf t = t')
    (hl : edgeCast V ha hd l = l') (hm : edgeCast V hb he m = m')
    (hn : edgeCast V hc hf n = n')
    (α : D.Cell p r l m) (β : D.Cell q t m n) :
    D.hComp (α.castObj ha hb hd he hp hr hl hm) (β.castObj hb hc he hf hq ht hm hn) =
      (D.hComp α β).castObj ha hc hd hf
        (by rw [edgeCast_edgeComp H ha hb hc, hp, hq])
        (by rw [edgeCast_edgeComp H hd he hf, hr, ht]) hl hn := by
  subst ha hb hc hd he hf hp hq hr ht hl hm hn
  rfl

/-- Corner-and-boundary transport of the left factor of a horizontal pasting, away from the
common edge. -/
@[simp]
theorem hComp_castObj_left {a b c d e f a' d' : O}
    (ha : a = a') (hd : d = d')
    {p : Edge H a b} {p' : Edge H a' b} {q : Edge H b c}
    {r : Edge H d e} {r' : Edge H d' e} {t : Edge H e f}
    {l : Edge V a d} {l' : Edge V a' d'} {m : Edge V b e} {n : Edge V c f}
    (hp : edgeCast H ha rfl p = p') (hr : edgeCast H hd rfl r = r')
    (hl : edgeCast V ha hd l = l')
    (α : D.Cell p r l m) (β : D.Cell q t m n) :
    D.hComp (α.castObj ha rfl hd rfl hp hr hl (edgeCast_rfl V m)) β =
      (D.hComp α β).castObj ha rfl hd rfl
        (by rw [edgeCast_edgeComp H ha rfl rfl, hp, edgeCast_rfl])
        (by rw [edgeCast_edgeComp H hd rfl rfl, hr, edgeCast_rfl]) hl (edgeCast_rfl V n) := by
  subst ha hd hp hr hl
  rfl

/-- Corner-and-boundary transport of the right factor of a horizontal pasting, away from the
common edge. -/
@[simp]
theorem hComp_castObj_right {a b c d e f c' f' : O}
    (hc : c = c') (hf : f = f')
    {p : Edge H a b} {q : Edge H b c} {q' : Edge H b c'}
    {r : Edge H d e} {t : Edge H e f} {t' : Edge H e f'}
    {l : Edge V a d} {m : Edge V b e} {n : Edge V c f} {n' : Edge V c' f'}
    (hq : edgeCast H rfl hc q = q') (ht : edgeCast H rfl hf t = t')
    (hn : edgeCast V hc hf n = n')
    (α : D.Cell p r l m) (β : D.Cell q t m n) :
    D.hComp α (β.castObj rfl hc rfl hf hq ht (edgeCast_rfl V m) hn) =
      (D.hComp α β).castObj rfl hc rfl hf
        (by rw [edgeCast_edgeComp H rfl rfl hc, edgeCast_rfl, hq])
        (by rw [edgeCast_edgeComp H rfl rfl hf, edgeCast_rfl, ht]) (edgeCast_rfl V l) hn := by
  subst hc hf hq ht hn
  rfl

/-- Corner-and-boundary transport commutes with vertical pasting. -/
@[simp]
theorem vComp_castObj_castObj {a b c d e f a' b' c' d' e' f' : O}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') (he : e = e') (hf : f = f')
    {p : Edge H a b} {p' : Edge H a' b'} {q : Edge H c d} {q' : Edge H c' d'}
    {r : Edge H e f} {r' : Edge H e' f'}
    {l : Edge V a c} {l' : Edge V a' c'} {m : Edge V b d} {m' : Edge V b' d'}
    {n : Edge V c e} {n' : Edge V c' e'} {t : Edge V d f} {t' : Edge V d' f'}
    (hp : edgeCast H ha hb p = p') (hq : edgeCast H hc hd q = q')
    (hr : edgeCast H he hf r = r') (hl : edgeCast V ha hc l = l')
    (hm : edgeCast V hb hd m = m') (hn : edgeCast V hc he n = n')
    (ht : edgeCast V hd hf t = t')
    (α : D.Cell p q l m) (β : D.Cell q r n t) :
    D.vComp (α.castObj ha hb hc hd hp hq hl hm) (β.castObj hc hd he hf hq hr hn ht) =
      (D.vComp α β).castObj ha hb he hf hp hr
        (by rw [edgeCast_edgeComp V ha hc he, hl, hn])
        (by rw [edgeCast_edgeComp V hb hd hf, hm, ht]) := by
  subst ha hb hc hd he hf hp hq hr hl hm hn ht
  rfl

/-- Corner-and-boundary transport of the upper factor of a vertical pasting, away from the
common edge. -/
@[simp]
theorem vComp_castObj_top {a b c d e f a' b' : O}
    (ha : a = a') (hb : b = b')
    {p : Edge H a b} {p' : Edge H a' b'} {q : Edge H c d} {r : Edge H e f}
    {l : Edge V a c} {l' : Edge V a' c} {m : Edge V b d} {m' : Edge V b' d}
    {n : Edge V c e} {t : Edge V d f}
    (hp : edgeCast H ha hb p = p') (hl : edgeCast V ha rfl l = l')
    (hm : edgeCast V hb rfl m = m')
    (α : D.Cell p q l m) (β : D.Cell q r n t) :
    D.vComp (α.castObj ha hb rfl rfl hp (edgeCast_rfl H q) hl hm) β =
      (D.vComp α β).castObj ha hb rfl rfl hp (edgeCast_rfl H r)
        (by rw [edgeCast_edgeComp V ha rfl rfl, hl, edgeCast_rfl])
        (by rw [edgeCast_edgeComp V hb rfl rfl, hm, edgeCast_rfl]) := by
  subst ha hb hp hl hm
  rfl

/-- Corner-and-boundary transport of the lower factor of a vertical pasting, away from the
common edge. -/
@[simp]
theorem vComp_castObj_bottom {a b c d e f e' f' : O}
    (he : e = e') (hf : f = f')
    {p : Edge H a b} {q : Edge H c d} {r : Edge H e f} {r' : Edge H e' f'}
    {l : Edge V a c} {m : Edge V b d} {n : Edge V c e} {n' : Edge V c e'}
    {t : Edge V d f} {t' : Edge V d f'}
    (hr : edgeCast H he hf r = r') (hn : edgeCast V rfl he n = n')
    (ht : edgeCast V rfl hf t = t')
    (α : D.Cell p q l m) (β : D.Cell q r n t) :
    D.vComp α (β.castObj rfl rfl he hf (edgeCast_rfl H q) hr hn ht) =
      (D.vComp α β).castObj rfl rfl he hf (edgeCast_rfl H p) hr
        (by rw [edgeCast_edgeComp V rfl rfl he, edgeCast_rfl, hn])
        (by rw [edgeCast_edgeComp V rfl rfl hf, edgeCast_rfl, ht]) := by
  subst he hf hr hn ht
  rfl

/-- Transporting the endpoints of a horizontal identity cell gives the horizontal identity cell
on the transported vertical edge. -/
@[simp]
theorem castObj_hId {a b a' b' : O} (ha : a = a') (hb : b = b')
    {f : Edge V a b} {f' : Edge V a' b'} (hf : edgeCast V ha hb f = f') :
    (D.hId f).castObj ha ha hb hb (edgeCast_edgeId H ha) (edgeCast_edgeId H hb) hf hf =
      D.hId f' := by
  subst ha hb hf
  rfl

/-- Transporting the endpoints of a vertical identity cell gives the vertical identity cell
on the transported horizontal edge. -/
@[simp]
theorem castObj_vId {a b a' b' : O} (ha : a = a') (hb : b = b')
    {f : Edge H a b} {f' : Edge H a' b'} (hf : edgeCast H ha hb f = f') :
    (D.vId f).castObj ha hb ha hb hf hf (edgeCast_edgeId V ha) (edgeCast_edgeId V hb) =
      D.vId f' := by
  subst ha hb hf
  rfl

end Pasting

end DoubleCategoryStruct

open DoubleCategoryStruct

/-- A strict double category on objects `O` with horizontal edge category `H` and vertical edge
category `V`. Horizontal and vertical pasting of cells are associative and unital, after
transporting along the corresponding laws of `H` and `V` on the boundaries; they satisfy the
middle-four interchange law; the horizontal identity cells respect composition of vertical
edges and the vertical identity cells respect composition of horizontal edges; and the two
identity cells on an object agree. -/
structure StrictDoubleCategory (O : Type u) (H : Category.{h} O) (V : Category.{v} O) extends
    DoubleCategoryStruct.{s} O H V where
  /-- Left unit law for horizontal pasting. -/
  hId_hComp {a b c d : O} {p : Edge H a b} {q : Edge H c d} {l : Edge V a c} {r : Edge V b d}
    (α : Cell p q l r) :
    hComp (hId l) α = DoubleCategoryStruct.Cell.cast (D := toDoubleCategoryStruct)
      (Category.id_comp (self := H) p).symm (Category.id_comp (self := H) q).symm rfl rfl α
  /-- Right unit law for horizontal pasting. -/
  hComp_hId {a b c d : O} {p : Edge H a b} {q : Edge H c d} {l : Edge V a c} {r : Edge V b d}
    (α : Cell p q l r) :
    hComp α (hId r) = DoubleCategoryStruct.Cell.cast (D := toDoubleCategoryStruct)
      (Category.comp_id (self := H) p).symm (Category.comp_id (self := H) q).symm rfl rfl α
  /-- Left unit law for vertical pasting. -/
  vId_vComp {a b c d : O} {p : Edge H a b} {q : Edge H c d} {l : Edge V a c} {r : Edge V b d}
    (α : Cell p q l r) :
    vComp (vId p) α = DoubleCategoryStruct.Cell.cast (D := toDoubleCategoryStruct) rfl rfl
      (Category.id_comp (self := V) l).symm (Category.id_comp (self := V) r).symm α
  /-- Right unit law for vertical pasting. -/
  vComp_vId {a b c d : O} {p : Edge H a b} {q : Edge H c d} {l : Edge V a c} {r : Edge V b d}
    (α : Cell p q l r) :
    vComp α (vId q) = DoubleCategoryStruct.Cell.cast (D := toDoubleCategoryStruct) rfl rfl
      (Category.comp_id (self := V) l).symm (Category.comp_id (self := V) r).symm α
  /-- Associativity of horizontal pasting. -/
  hComp_assoc {a b c d e f g k : O} {p : Edge H a b} {q : Edge H b c} {r : Edge H c d}
    {p' : Edge H e f} {q' : Edge H f g} {r' : Edge H g k} {l : Edge V a e} {m : Edge V b f}
    {n : Edge V c g} {t : Edge V d k} (α : Cell p p' l m) (β : Cell q q' m n)
    (γ : Cell r r' n t) :
    hComp (hComp α β) γ = DoubleCategoryStruct.Cell.cast (D := toDoubleCategoryStruct)
      (Category.assoc (self := H) p q r).symm (Category.assoc (self := H) p' q' r').symm rfl rfl
      (hComp α (hComp β γ))
  /-- Associativity of vertical pasting. -/
  vComp_assoc {a b c d e f g k : O} {p : Edge H a b} {q : Edge H c d} {r : Edge H e f}
    {t : Edge H g k} {l : Edge V a c} {m : Edge V c e} {n : Edge V e g} {l' : Edge V b d}
    {m' : Edge V d f} {n' : Edge V f k} (α : Cell p q l l') (β : Cell q r m m')
    (γ : Cell r t n n') :
    vComp (vComp α β) γ = DoubleCategoryStruct.Cell.cast (D := toDoubleCategoryStruct) rfl rfl
      (Category.assoc (self := V) l m n).symm (Category.assoc (self := V) l' m' n').symm
      (vComp α (vComp β γ))
  /-- The middle-four interchange law: a two-by-two grid of cells has the same pasting whether
  its rows or its columns are pasted first. -/
  interchange {a b c d e f g k i : O} {p : Edge H a b} {q : Edge H b c} {r : Edge H d e}
    {t : Edge H e f} {x : Edge H g k} {y : Edge H k i} {l : Edge V a d} {m : Edge V b e}
    {n : Edge V c f} {l' : Edge V d g} {m' : Edge V e k} {n' : Edge V f i}
    (α : Cell p r l m) (β : Cell q t m n) (γ : Cell r x l' m') (δ : Cell t y m' n') :
    vComp (hComp α β) (hComp γ δ) = hComp (vComp α γ) (vComp β δ)
  /-- The horizontal identity cell on a composite of vertical edges is the vertical pasting of
  the horizontal identity cells. -/
  hId_comp {a b c : O} (f : Edge V a b) (g : Edge V b c) :
    hId (edgeComp V f g) = vComp (hId f) (hId g)
  /-- The vertical identity cell on a composite of horizontal edges is the horizontal pasting of
  the vertical identity cells. -/
  vId_comp {a b c : O} (f : Edge H a b) (g : Edge H b c) :
    vId (edgeComp H f g) = hComp (vId f) (vId g)
  /-- The horizontal identity cell on the identity vertical edge of an object is the vertical
  identity cell on its identity horizontal edge. -/
  hId_id (a : O) : hId (edgeId V a) = vId (edgeId H a)

namespace StrictDoubleCategory

attribute [simp] hId_hComp hComp_hId vId_vComp vComp_vId

variable {O : Type u} {H : Category.{h} O} {V : Category.{v} O}
  (D : StrictDoubleCategory.{s} O H V)

/-- The vertical identity cell on an identity horizontal edge is a left unit for horizontal
pasting, since it is the horizontal identity cell on the identity vertical edge. -/
@[simp]
theorem vId_edgeId_hComp {a b d : O} {p : Edge H a b} {q : Edge H a d} {r : Edge V b d}
    (α : D.Cell p q (edgeId V a) r) :
    D.hComp (D.vId (edgeId H a)) α = α.cast (Category.id_comp (self := H) p).symm
      (Category.id_comp (self := H) q).symm rfl rfl := by
  rw [← hId_id, hId_hComp]

/-- The vertical identity cell on an identity horizontal edge is a right unit for horizontal
pasting, since it is the horizontal identity cell on the identity vertical edge. -/
@[simp]
theorem hComp_vId_edgeId {a b c : O} {p : Edge H a b} {q : Edge H c b} {l : Edge V a c}
    (α : D.Cell p q l (edgeId V b)) :
    D.hComp α (D.vId (edgeId H b)) = α.cast (Category.comp_id (self := H) p).symm
      (Category.comp_id (self := H) q).symm rfl rfl := by
  rw [← hId_id, hComp_hId]

/-- The horizontal identity cell on an identity vertical edge is a left unit for vertical pasting,
since it is the vertical identity cell on the identity horizontal edge. -/
@[simp]
theorem hId_edgeId_vComp {a c d : O} {p : Edge H c d} {l : Edge V a c} {r : Edge V a d}
    (α : D.Cell (edgeId H a) p l r) :
    D.vComp (D.hId (edgeId V a)) α = α.cast rfl rfl (Category.id_comp (self := V) l).symm
      (Category.id_comp (self := V) r).symm := by
  rw [hId_id, vId_vComp]

/-- The horizontal identity cell on an identity vertical edge is a right unit for vertical
pasting, since it is the vertical identity cell on the identity horizontal edge. -/
@[simp]
theorem vComp_hId_edgeId {a b c : O} {p : Edge H a b} {l : Edge V a c} {r : Edge V b c}
    (α : D.Cell p (edgeId H c) l r) :
    D.vComp α (D.hId (edgeId V c)) = α.cast rfl rfl (Category.comp_id (self := V) l).symm
      (Category.comp_id (self := V) r).symm := by
  rw [hId_id, vComp_vId]

end StrictDoubleCategory

end TauCeti
