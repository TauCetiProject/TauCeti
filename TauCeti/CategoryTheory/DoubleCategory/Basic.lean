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
cell along equalities, in the manner of `Quiver.Hom.cast`. The file supplies the identity,
composition and cancellation laws of this transport, its comparison with heterogeneous equality,
and its interaction with both pastings and both identity cells, so that the laws can be used by
rewriting without manipulating heterogeneous equalities.

## Main declarations

* `TauCeti.DoubleCategoryStruct`: boundary-indexed cells with identities and both pastings.
* `TauCeti.DoubleCategoryStruct.Cell.cast`: transport of a cell along equalities of its
  boundary edges.
* `TauCeti.DoubleCategoryStruct.Cell.castObj`: transport of a cell along equalities of its four
  corner objects, with its composition law and its interaction with transport of boundary edges,
  both pastings and both identity cells.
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

/-- Change the two endpoints of a morphism of an explicitly supplied category structure `C` along
equalities: `Quiver.Hom.cast` for the quiver of `C`. -/
abbrev _root_.CategoryTheory.Category.edgeCast {O : Type u} (C : Category.{h} O) {a b a' b' : O}
    (ha : a = a') (hb : b = b') (f : Edge C a b) : Edge C a' b' :=
  @Quiver.Hom.cast O C.toCategoryStruct.toQuiver a b a' b' ha hb f

/-- Two successive changes of the endpoints of a morphism compose: `Quiver.Hom.cast_cast` for the
quiver of an explicitly supplied category structure `C`. -/
theorem _root_.CategoryTheory.Category.edgeCast_edgeCast {O : Type u} (C : Category.{h} O)
    {a b a' b' a'' b'' : O} (ha : a = a') (hb : b = b') (ha' : a' = a'') (hb' : b' = b'')
    (f : Edge C a b) :
    C.edgeCast ha' hb' (C.edgeCast ha hb f) = C.edgeCast (ha.trans ha') (hb.trans hb') f := by
  subst ha hb ha' hb'
  rfl

/-- Changing both endpoints of an identity morphism along one equality gives the identity
morphism. -/
@[simp]
theorem _root_.CategoryTheory.Category.edgeCast_edgeId {O : Type u} (C : Category.{h} O)
    {a a' : O} (ha : a = a') : C.edgeCast ha ha (edgeId C a) = edgeId C a' := by
  subst ha
  rfl

/-- Changing the endpoints of a composite changes the endpoints of both factors, for any equality
at the middle object. -/
theorem _root_.CategoryTheory.Category.edgeCast_edgeComp {O : Type u} (C : Category.{h} O)
    {a b c a' b' c' : O} (ha : a = a') (hb : b = b') (hc : c = c') (f : Edge C a b)
    (g : Edge C b c) :
    C.edgeCast ha hc (edgeComp C f g) = edgeComp C (C.edgeCast ha hb f) (C.edgeCast hb hc g) := by
  subst ha hb hc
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

variable {a b c d a' b' c' d' a'' b'' c'' d'' : O} {p p' : Edge H a b} {q q' : Edge H c d}
  {l l' : Edge V a c} {r r' : Edge V b d}

/-- Change the four corner objects of a cell along equalities. Each boundary edge is transported
along the equalities of its two endpoints by `CategoryTheory.Category.edgeCast`. -/
def _root_.TauCeti.DoubleCategoryStruct.Cell.castObj
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') (α : D.Cell p q l r) :
    D.Cell (H.edgeCast ha hb p) (H.edgeCast hc hd q) (V.edgeCast ha hc l)
      (V.edgeCast hb hd r) := by
  subst ha hb hc hd
  exact α

@[simp]
theorem _root_.TauCeti.DoubleCategoryStruct.Cell.castObj_rfl (α : D.Cell p q l r) :
    α.castObj rfl rfl rfl rfl = α :=
  rfl

theorem _root_.TauCeti.DoubleCategoryStruct.Cell.castObj_heq
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') (α : D.Cell p q l r) :
    α.castObj ha hb hc hd ≍ α := by
  subst ha hb hc hd
  rfl

/-- A cell is the transport of another along equalities of corner objects and of boundary edges
exactly when the two are heterogeneously equal. This turns a heterogeneous equality of cells into
an equation between cells of one type. -/
theorem _root_.TauCeti.DoubleCategoryStruct.Cell.eq_cast_castObj_iff_heq
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    {p₁ : Edge H a' b'} {q₁ : Edge H c' d'} {l₁ : Edge V a' c'} {r₁ : Edge V b' d'}
    (hp : H.edgeCast ha hb p = p₁) (hq : H.edgeCast hc hd q = q₁)
    (hl : V.edgeCast ha hc l = l₁) (hr : V.edgeCast hb hd r = r₁)
    (α : D.Cell p q l r) (β : D.Cell p₁ q₁ l₁ r₁) :
    β = (α.castObj ha hb hc hd).cast hp hq hl hr ↔ β ≍ α := by
  subst ha hb hc hd hp hq hl hr
  exact heq_iff_eq.symm

/-- Transport of cells along equalities of corner objects is injective. -/
@[simp]
theorem Cell.castObj_inj (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    {α β : D.Cell p q l r} : α.castObj ha hb hc hd = β.castObj ha hb hc hd ↔ α = β := by
  subst ha hb hc hd
  rfl

/-- Two successive transports along equalities of corner objects compose, up to the transport of
boundary edges along `CategoryTheory.Category.edgeCast_edgeCast`. -/
@[simp]
theorem _root_.TauCeti.DoubleCategoryStruct.Cell.castObj_castObj
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    (ha' : a' = a'') (hb' : b' = b'') (hc' : c' = c'') (hd' : d' = d'') (α : D.Cell p q l r) :
    (α.castObj ha hb hc hd).castObj ha' hb' hc' hd' =
      (α.castObj (ha.trans ha') (hb.trans hb') (hc.trans hc') (hd.trans hd')).cast
        (H.edgeCast_edgeCast ha hb ha' hb' p).symm (H.edgeCast_edgeCast hc hd hc' hd' q).symm
        (V.edgeCast_edgeCast ha hc ha' hc' l).symm (V.edgeCast_edgeCast hb hd hb' hd' r).symm := by
  subst ha hb hc hd ha' hb' hc' hd'
  rfl

/-- Transport along equalities of corner objects commutes with transport along equalities of
boundary edges. -/
@[simp]
theorem _root_.TauCeti.DoubleCategoryStruct.Cell.castObj_cast
    (hp : p = p') (hq : q = q') (hl : l = l') (hr : r = r')
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') (α : D.Cell p q l r) :
    (α.cast hp hq hl hr).castObj ha hb hc hd =
      (α.castObj ha hb hc hd).cast (congrArg (H.edgeCast ha hb) hp)
        (congrArg (H.edgeCast hc hd) hq) (congrArg (V.edgeCast ha hc) hl)
        (congrArg (V.edgeCast hb hd) hr) := by
  subst hp hq hl hr
  rfl

/-- Transporting a cell along equalities of corner objects and then along their inverses returns
the cell, up to transport of its boundary edges. -/
theorem _root_.TauCeti.DoubleCategoryStruct.Cell.castObj_castObj_symm
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    (α : D.Cell p q l r) :
    (α.castObj ha hb hc hd).castObj ha.symm hb.symm hc.symm hd.symm =
      α.cast (H.edgeCast_edgeCast ha hb ha.symm hb.symm p).symm
        (H.edgeCast_edgeCast hc hd hc.symm hd.symm q).symm
        (V.edgeCast_edgeCast ha hc ha.symm hc.symm l).symm
        (V.edgeCast_edgeCast hb hd hb.symm hd.symm r).symm := by
  subst ha hb hc hd
  rfl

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

/-- Transport along equalities of corner objects commutes with horizontal pasting: transporting
both cells, with the same equalities on the endpoints of their common vertical edge, transports
the pasted cell. -/
@[simp]
theorem hComp_castObj_castObj {a' b' c' d' e' f' : O} (ha : a = a') (hb : b = b') (hc : c = c')
    (hd : d = d') (he : e = e') (hf : f = f') {p : Edge H a b} {q : Edge H b c} {r : Edge H d e}
    {t : Edge H e f} {l : Edge V a d} {m : Edge V b e} {n : Edge V c f}
    (α : D.Cell p r l m) (β : D.Cell q t m n) :
    D.hComp (α.castObj ha hb hd he) (β.castObj hb hc he hf) =
      ((D.hComp α β).castObj ha hc hd hf).cast (H.edgeCast_edgeComp ha hb hc p q)
        (H.edgeCast_edgeComp hd he hf r t) rfl rfl := by
  subst ha hb hc hd he hf
  rfl

/-- Transport along equalities of corner objects commutes with vertical pasting: transporting
both cells, with the same equalities on the endpoints of their common horizontal edge, transports
the pasted cell. -/
@[simp]
theorem vComp_castObj_castObj {a' b' c' d' e' f' : O} (ha : a = a') (hb : b = b') (hc : c = c')
    (hd : d = d') (he : e = e') (hf : f = f') {p : Edge H a b} {q : Edge H c d} {r : Edge H e f}
    {l : Edge V a c} {m : Edge V b d} {n : Edge V c e} {t : Edge V d f}
    (α : D.Cell p q l m) (β : D.Cell q r n t) :
    D.vComp (α.castObj ha hb hc hd) (β.castObj hc hd he hf) =
      ((D.vComp α β).castObj ha hb he hf).cast rfl rfl (V.edgeCast_edgeComp ha hc he l n)
        (V.edgeCast_edgeComp hb hd hf m t) := by
  subst ha hb hc hd he hf
  rfl

/-- The transport of a horizontal identity cell along equalities of corner objects is the
horizontal identity cell on the transported vertical edge. -/
@[simp]
theorem castObj_hId {a' b' : O} (ha : a = a') (hb : b = b') (f : Edge V a b) :
    (D.hId f).castObj ha ha hb hb =
      (D.hId (V.edgeCast ha hb f)).cast (H.edgeCast_edgeId ha).symm (H.edgeCast_edgeId hb).symm
        rfl rfl := by
  subst ha hb
  rfl

/-- The transport of a vertical identity cell along equalities of corner objects is the
vertical identity cell on the transported horizontal edge. -/
@[simp]
theorem castObj_vId {a' b' : O} (ha : a = a') (hb : b = b') (f : Edge H a b) :
    (D.vId f).castObj ha hb ha hb =
      (D.vId (H.edgeCast ha hb f)).cast rfl rfl (V.edgeCast_edgeId ha).symm
        (V.edgeCast_edgeId hb).symm := by
  subst ha hb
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

end StrictDoubleCategory

end TauCeti
