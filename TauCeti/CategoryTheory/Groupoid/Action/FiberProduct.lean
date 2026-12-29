/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Groupoid.Action

/-!
# The diagonal action on a fibre product

Let a category `C` act on `p : X → C` and on `q : Y → C` (`TauCeti.GroupoidAction`). It then acts
diagonally on the fibre product `X ×_C Y = {(x, y) | p x = q y}` along the common value of the
anchors (`TauCeti.GroupoidAction.fiberProductAnchor p q`), by `g · (x, y) = (g · x, g · y)`.

## Main definitions

* `TauCeti.GroupoidAction.fiberProductAnchor p q`: the anchor of the fibre product.
* `TauCeti.GroupoidAction.instFiberProduct`: the diagonal action on a fibre product.

## References

* I. Moerdijk and J. Mrčun, *Introduction to Foliations and Lie Groupoids*, Cambridge Studies in
  Advanced Mathematics 91, Cambridge University Press, 2003, Section 5.3.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti

namespace GroupoidAction

variable {C : Type*} [Category C] {X Y : Type*}

variable (p : X → C) (q : Y → C)

/-- The common value `p x = q y` of two maps to `C` at a point `(x, y)` of their fibre product. -/
def fiberProductAnchor (z : {z : X × Y // p z.1 = q z.2}) : C :=
  p z.val.1

variable {p q}

omit [Category C] in
/-- The anchor of a fibre product is the anchor of the first component. -/
@[simp]
theorem fiberProductAnchor_eq_fst (z : {z : X × Y // p z.1 = q z.2}) :
    fiberProductAnchor p q z = p z.val.1 :=
  (rfl)

omit [Category C] in
/-- The anchor of a fibre product is the anchor of the second component. -/
theorem fiberProductAnchor_eq_snd (z : {z : X × Y // p z.1 = q z.2}) :
    fiberProductAnchor p q z = q z.val.2 :=
  z.property

variable [GroupoidAction C p] [GroupoidAction C q]

/-- **The diagonal action.** For actions of `C` on `p : X → C` and `q : Y → C`, an arrow `g` acts on
the points `(x, y)` of the fibre product `X ×_C Y` over its source by
`g · (x, y) = (g · x, g · y)`. -/
instance instFiberProduct : GroupoidAction C (fiberProductAnchor p q) where
  act g z h := ⟨(act g z.val.1 (h.trans (fiberProductAnchor_eq_fst z)),
      act g z.val.2 (h.trans (fiberProductAnchor_eq_snd z))),
    (p_act g _ _).trans (p_act g _ _).symm⟩
  p_act g z h := (fiberProductAnchor_eq_fst _).trans
    (p_act g z.val.1 (h.trans (fiberProductAnchor_eq_fst z)))
  act_unit z := Subtype.ext <| Prod.ext
    ((act_congr (by rw [fiberProductAnchor_eq_fst]) rfl _ _).trans (act_unit z.val.1))
    ((act_congr (by rw [fiberProductAnchor_eq_snd]) rfl _ _).trans (act_unit z.val.2))
  act_comp g k z hg hgk := Subtype.ext <| Prod.ext
    (act_comp g k z.val.1 (hg.trans (fiberProductAnchor_eq_fst z)) hgk)
    (act_comp g k z.val.2 (hg.trans (fiberProductAnchor_eq_snd z)) hgk)

/-- An arrow acts on both components of a point of a fibre product. -/
@[simp]
theorem _root_.Quiver.Total.coe_act_fiberProduct (g : Quiver.Total C)
    (z : {z : X × Y // p z.1 = q z.2}) (h : g.left = fiberProductAnchor p q z) :
    (act g z h).val = (act g z.val.1 (h.trans (fiberProductAnchor_eq_fst z)),
      act g z.val.2 (h.trans (fiberProductAnchor_eq_snd z))) :=
  (rfl)

end GroupoidAction

end TauCeti
