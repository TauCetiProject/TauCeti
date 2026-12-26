/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Groupoid.Bibundle

/-!
# Orbit spaces and balanced products of groupoid actions

Let a groupoid `C` act on a map `p : X → C` (`TauCeti.GroupoidAction C p`). Two points of `X` are
in the same orbit when an arrow carries one to the other
(`TauCeti.GroupoidAction.orbitSetoid p`). If the action is free, it is principal over the
projection `X → X / C` to the orbit space
(`TauCeti.GroupoidAction.isPrincipal_quotientMk`).

Let `C` act on `p : X → C` and on `q : Y → C`. It then acts diagonally on the fibre product
`X ×_C Y = {(x, y) | p x = q y}` along the common value of the anchors
(`TauCeti.GroupoidAction.fiberProductAnchor p q`), by `g · (x, y) = (g · x, g · y)`. The orbit space
of this action is the **balanced product** `X ×_C Y / C`
(`TauCeti.GroupoidAction.BalancedProduct p q`). When the action on `X` is written as a right action,
`x · g = g⁻¹ · x`, the orbits are those of `(x, y) · g = (x · g, g⁻¹ · y)`. The balanced product is
the space underlying the composite of two bibundles.

If the action on `X` is principal over `a : X → B`, then the diagonal action is principal over the
projection to the balanced product (`TauCeti.GroupoidAction.IsPrincipal.fiberProduct`), and the
arrow carrying `(x, y)` to `(x', y')` is the arrow carrying `x` to `x'`
(`TauCeti.GroupoidAction.IsPrincipal.div_fiberProduct`). The map `[x, y] ↦ a x` is well defined
(`TauCeti.GroupoidAction.BalancedProduct.base`), and `[x, y] = [x', y']` exactly when `a x = a x'`
and the arrow carrying `x` to `x'` carries `y` to `y'`
(`TauCeti.GroupoidAction.BalancedProduct.mk_eq_mk_iff_of_isPrincipal`).

## Main definitions

* `TauCeti.GroupoidAction.orbitSetoid p`: the orbit relation of a groupoid action.
* `TauCeti.GroupoidAction.instFiberProduct`: the diagonal action on a fibre product.
* `TauCeti.GroupoidAction.BalancedProduct p q`: the balanced product of two actions.
* `TauCeti.GroupoidAction.BalancedProduct.lift`: the map out of the balanced product induced by an
  invariant map.

## Main results

* `TauCeti.GroupoidAction.isPrincipal_quotientMk`: a free action is principal over its orbit
  space.
* `TauCeti.GroupoidAction.IsPrincipal.fiberProduct`: the diagonal action is principal over the
  balanced product when the first action is principal.

## References

* I. Moerdijk and J. Mrčun, *Introduction to Foliations and Lie Groupoids*, Cambridge Studies in
  Advanced Mathematics 91, Cambridge University Press, 2003, Section 5.4.
* C. Blohmann, *Stacky Lie groups*, Int. Math. Res. Not. IMRN 2008, Section 2 (composition of
  bibundles).
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti

namespace GroupoidAction

variable {C : Type*} [Category C] {X Y : Type*}

/-! ### Orbit spaces -/

section Orbit

variable [IsGroupoid C]

/-- The **orbit relation** of an action of a groupoid on `p : X → C`: two points are related when
an arrow carries the first to the second. -/
def orbitSetoid (p : X → C) [GroupoidAction C p] : Setoid X where
  r x y := ∃ (g : Quiver.Total C) (h : g.left = p x), act g x h = y
  iseqv :=
    { refl := fun x ↦ ⟨⟨p x, p x, 𝟙 (p x)⟩, rfl, act_unit x⟩
      symm := by
        rintro x _ ⟨g, h, rfl⟩
        exact ⟨⟨g.right, g.left, inv g.hom⟩, (p_act g x h).symm,
          act_inv_act g x h⟩
      trans := by
        rintro x _ _ ⟨g, hg, rfl⟩ ⟨k, hk, rfl⟩
        have hgk : g.right = k.left := (p_act g x hg).symm.trans hk.symm
        exact ⟨g.comp k hgk, (Quiver.Total.comp_left g k hgk).trans hg, act_comp g k x hg hgk⟩ }

variable {p : X → C} [GroupoidAction C p]

/-- Two points are in the same orbit exactly when an arrow carries one to the other. -/
theorem orbitSetoid_iff {x y : X} :
    orbitSetoid p x y ↔ ∃ (g : Quiver.Total C) (h : g.left = p x), act g x h = y :=
  Iff.rfl

/-- **A free action is principal over its orbit space**: if only identity arrows fix points, then
two points of an orbit are related by exactly one arrow. -/
theorem isPrincipal_quotientMk
    (hfree : ∀ (g : Quiver.Total C) (x : X) (h : g.left = p x), act g x h = x →
      g = ⟨p x, p x, 𝟙 (p x)⟩) :
    IsPrincipal p (Quotient.mk (orbitSetoid p)) where
  apply_act g x h := (Quotient.sound (orbitSetoid_iff.2 ⟨g, h, rfl⟩)).symm
  existsUnique_act_eq {x y} hxy := by
    obtain ⟨g, hg, rfl⟩ := orbitSetoid_iff.1 (Quotient.exact hxy)
    refine ⟨g, ⟨hg, rfl⟩, ?_⟩
    rintro k ⟨hk, hkx⟩
    -- The arrow `k ≫ g⁻¹` fixes `x`, so it is an identity, and `k = (k ≫ g⁻¹) ≫ g = g`.
    have hr : k.right = g.right := (p_act k x hk).symm.trans ((congrArg p hkx).trans (p_act g x hg))
    have hinv := hfree (k.comp ⟨g.right, g.left, inv g.hom⟩ hr) x
      ((Quiver.Total.comp_left _ _ _).trans hk) <| by
        rw [act_comp k _ x hk hr]
        exact (act_congr rfl hkx _ (p_act g x hg).symm).trans (act_inv_act g x hg)
    obtain ⟨a, b, f⟩ := k
    obtain ⟨c, d, f'⟩ := g
    obtain rfl : b = d := hr
    obtain rfl : a = p x := hk
    obtain rfl : c = p x := hg
    rw [Quiver.Total.mk_comp_mk] at hinv
    simpa [IsIso.comp_inv_eq] using hinv

end Orbit

/-! ### The diagonal action on a fibre product -/

section FiberProduct

variable (p : X → C) (q : Y → C)

/-- The common value `p x = q y` of two maps to `C` at a point `(x, y)` of their fibre product. -/
@[expose]
def fiberProductAnchor (z : {z : X × Y // p z.1 = q z.2}) : C :=
  p z.val.1

variable {p q}

omit [Category C] in
/-- The anchor of a fibre product is the anchor of the first component. -/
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
  act g z h := ⟨(act g z.val.1 h, act g z.val.2 (h.trans z.property)),
    (p_act g _ _).trans (p_act g _ _).symm⟩
  p_act g z h := p_act g z.val.1 h
  act_unit z := Subtype.ext <| Prod.ext (act_unit z.val.1) <|
    (act_congr (by rw [fiberProductAnchor_eq_snd]) rfl _ _).trans (act_unit z.val.2)
  act_comp g k z hg hgk := Subtype.ext <| Prod.ext (act_comp g k z.val.1 hg hgk)
    (act_comp g k z.val.2 (hg.trans z.property) hgk)

/-- An arrow acts on both components of a point of a fibre product. -/
@[simp]
theorem coe_act_fiberProduct (g : Quiver.Total C) (z : {z : X × Y // p z.1 = q z.2})
    (h : g.left = fiberProductAnchor p q z) :
    (act g z h).val = (act g z.val.1 (h.trans (fiberProductAnchor_eq_fst z)),
      act g z.val.2 (h.trans (fiberProductAnchor_eq_snd z))) :=
  (rfl)

end FiberProduct

/-! ### Balanced products -/

variable [IsGroupoid C]

/-- The **balanced product** of two actions of a groupoid `C`, on `p : X → C` and on `q : Y → C`:
the orbit space of the diagonal action on the fibre product `X ×_C Y`. -/
abbrev BalancedProduct (p : X → C) (q : Y → C) [GroupoidAction C p] [GroupoidAction C q] : Type _ :=
  Quotient (orbitSetoid (fiberProductAnchor p q))

namespace BalancedProduct

variable (p : X → C) (q : Y → C) [GroupoidAction C p] [GroupoidAction C q]

/-- The projection `(x, y) ↦ [x, y]` from the fibre product to the balanced product. -/
abbrev mk (z : {z : X × Y // p z.1 = q z.2}) : BalancedProduct p q :=
  Quotient.mk (orbitSetoid (fiberProductAnchor p q)) z

variable {p q}

/-- Two points of the fibre product have the same class in the balanced product exactly when one
arrow carries both components of the first to those of the second. -/
theorem mk_eq_mk_iff {z z' : {z : X × Y // p z.1 = q z.2}} :
    mk p q z = mk p q z' ↔ ∃ (g : Quiver.Total C) (h : g.left = p z.val.1),
      act g z.val.1 h = z'.val.1 ∧ act g z.val.2 (h.trans z.property) = z'.val.2 := by
  rw [Quotient.eq, orbitSetoid_iff]
  simp only [Subtype.ext_iff, coe_act_fiberProduct, Prod.ext_iff, fiberProductAnchor_eq_fst]

/-- Points in the same orbit of the diagonal action have the same class. -/
@[simp]
theorem mk_act (g : Quiver.Total C) (z : {z : X × Y // p z.1 = q z.2})
    (h : g.left = fiberProductAnchor p q z) : mk p q (act g z h) = mk p q z :=
  (Quotient.sound (orbitSetoid_iff.2 ⟨g, h, rfl⟩)).symm

/-- A map on the fibre product that is invariant under the diagonal action descends to the balanced
product. -/
def lift {Z : Sort*} (F : {z : X × Y // p z.1 = q z.2} → Z)
    (hF : ∀ (g : Quiver.Total C) (z : {z : X × Y // p z.1 = q z.2})
      (h : g.left = fiberProductAnchor p q z), F (act g z h) = F z) :
    BalancedProduct p q → Z :=
  Quotient.lift F fun z _ hz ↦ by
    obtain ⟨g, h, rfl⟩ := orbitSetoid_iff.1 hz
    exact (hF g z h).symm

/-- The map induced by an invariant map takes its value on representatives. -/
@[simp]
theorem lift_mk {Z : Sort*} (F : {z : X × Y // p z.1 = q z.2} → Z)
    (hF : ∀ (g : Quiver.Total C) (z : {z : X × Y // p z.1 = q z.2})
      (h : g.left = fiberProductAnchor p q z), F (act g z h) = F z)
    (z : {z : X × Y // p z.1 = q z.2}) : lift F hF (mk p q z) = F z :=
  (rfl)

section Base

variable {B : Type*} {a : X → B} (hP : IsPrincipal p a)

variable (q) in
/-- The map `[x, y] ↦ a x` from the balanced product to the base of a principal action on its first
factor. -/
def base : BalancedProduct p q → B :=
  lift (fun z ↦ a z.val.1) fun g z h ↦ by
    rw [coe_act_fiberProduct]
    exact hP.apply_act g z.val.1 _

/-- The map to the base sends `[x, y]` to `a x`. -/
@[simp]
theorem base_mk (z : {z : X × Y // p z.1 = q z.2}) : base q hP (mk p q z) = a z.val.1 :=
  (rfl)

/-- When the action on the first factor is principal over `a`, two pairs `(x, y)` and `(x', y')`
have the same class exactly when `a x = a x'` and the arrow carrying `x` to `x'` carries `y` to
`y'`. -/
theorem mk_eq_mk_iff_of_isPrincipal {z z' : {z : X × Y // p z.1 = q z.2}} :
    mk p q z = mk p q z' ↔ ∃ h : a z.val.1 = a z'.val.1,
      act (hP.div h) z.val.2 ((hP.div_left h).trans z.property) = z'.val.2 := by
  rw [mk_eq_mk_iff]
  constructor
  · rintro ⟨g, hg, h₁, h₂⟩
    have h : a z.val.1 = a z'.val.1 := hP.apply_eq_apply_iff.2 ⟨g, hg, h₁⟩
    exact ⟨h, (act_congr ((hP.eq_div_iff h).2 ⟨hg, h₁⟩).symm rfl _ _).trans h₂⟩
  · rintro ⟨h, h₂⟩
    exact ⟨hP.div h, hP.div_left h, hP.act_div h, h₂⟩

end Base

end BalancedProduct

namespace IsPrincipal

variable {p : X → C} {q : Y → C} [GroupoidAction C p] [GroupoidAction C q]
  {B : Type*} {a : X → B} (hP : IsPrincipal p a)

variable (q) in
include hP in
/-- **The diagonal action is principal over the balanced product** when the action on the first
factor is principal. -/
theorem fiberProduct : IsPrincipal (fiberProductAnchor p q) (BalancedProduct.mk p q) :=
  isPrincipal_quotientMk fun _ _ h hz ↦ (hP.act_eq_self_iff h).1 <|
    (congrArg Prod.fst (coe_act_fiberProduct _ _ h)).symm.trans
      (congrArg (fun z ↦ z.val.1) hz)

/-- The arrow carrying a point `(x, y)` of the fibre product to a point `(x', y')` of the same orbit
is the arrow carrying `x` to `x'`. -/
theorem div_fiberProduct {z z' : {z : X × Y // p z.1 = q z.2}}
    (h : BalancedProduct.mk p q z = BalancedProduct.mk p q z') (h' : a z.val.1 = a z'.val.1) :
    (hP.fiberProduct q).div h = hP.div h' := by
  refine (hP.eq_div_iff _).2 ⟨(hP.fiberProduct q).div_left h, ?_⟩
  exact (congrArg Prod.fst (coe_act_fiberProduct _ _ _)).symm.trans
    (congrArg (fun z ↦ z.val.1) ((hP.fiberProduct q).act_div h))

end IsPrincipal

end GroupoidAction

end TauCeti
