/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Prod
public import TauCeti.CategoryTheory.Groupoid.Action.FiberProduct
public import TauCeti.CategoryTheory.Groupoid.Bibundle

/-!
# Balanced products of groupoid actions

Let a groupoid `C` act on `p : X → C` and on `q : Y → C` (`TauCeti.GroupoidAction`). The
**balanced product** `X ×_C Y / C` (`TauCeti.GroupoidAction.BalancedProduct p q`) is the orbit space
of the diagonal action `g · (x, y) = (g · x, g · y)` on the fibre product
`X ×_C Y = {(x, y) | p x = q y}`. When the action on `X` is written as a right action,
`x · g = g⁻¹ · x`, the orbits are those of `(x, y) · g = (x · g, g⁻¹ · y)`. The balanced product is
the space underlying the composite of two bibundles.

If the action on `X` is principal over `a : X → B`, then the diagonal action is principal over the
projection to the balanced product (`TauCeti.GroupoidAction.IsPrincipal.fiberProduct`), and the
arrow carrying `(x, y)` to `(x', y')` is the arrow carrying `x` to `x'`
(`TauCeti.GroupoidAction.IsPrincipal.div_fiberProduct`). The map `[x, y] ↦ a x` is well defined
(`TauCeti.GroupoidAction.BalancedProduct.base`, for any invariant map `a`), and `[x, y] = [x', y']`
exactly when `a x = a x'` and the arrow carrying `x` to `x'` carries `y` to `y'`
(`TauCeti.GroupoidAction.BalancedProduct.mk_eq_mk_iff_of_isPrincipal`).

**Slices.** A map `σ : S → X` gives a map `(s, y) ↦ [σ s, y]` from the *slice*
`{(s, y) | p (σ s) = q y}` to the balanced product (`TauCeti.GroupoidAction.sliceMap`). If the
action on `X` is principal over `a` and `a ∘ σ` is injective, for instance if `σ` is a section of
`a` over a subset of `B`, then this map is injective
(`TauCeti.GroupoidAction.IsPrincipal.sliceMap_injective`). For every `σ`, its values are the classes
`[x, y]` with `a x = a (σ s)` for some `s` (`TauCeti.GroupoidAction.IsPrincipal.range_sliceMap`; for
this it is enough that the fibres of `a` are the orbits, `TauCeti.GroupoidAction.range_sliceMap`),
and `[x, y]` is the image of `(s, g · y)`, where `g` is the arrow carrying `x` to `σ s`
(`TauCeti.GroupoidAction.IsPrincipal.sliceCoord`).

## Main definitions

* `TauCeti.GroupoidAction.BalancedProduct p q`: the balanced product of two actions.
* `TauCeti.GroupoidAction.BalancedProduct.lift`: the map out of the balanced product induced by an
  invariant map.
* `TauCeti.GroupoidAction.sliceMap`: the map from a slice to the balanced product.
* `TauCeti.GroupoidAction.IsPrincipal.sliceCoord`: the coordinates of a point in a slice.

## Main results

* `TauCeti.GroupoidAction.IsPrincipal.fiberProduct`: the diagonal action is principal over the
  balanced product when the first action is principal.
* `TauCeti.GroupoidAction.IsPrincipal.sliceMap_eq_mk_iff`: the slice map in coordinates.
* `TauCeti.GroupoidAction.range_sliceMap`, `TauCeti.GroupoidAction.IsPrincipal.range_sliceMap`: the
  image of a slice is the preimage of the range of `a ∘ σ` under the projection to `B`.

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

variable {C : Type*} [Category C] [IsGroupoid C] {X Y : Type*}

/-! ### Balanced products -/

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
  simp only [Subtype.ext_iff, Quiver.Total.coe_act_fiberProduct, Prod.ext_iff,
    fiberProductAnchor_eq_fst]

/-- Points in the same orbit of the diagonal action have the same class. -/
@[simp]
theorem _root_.Quiver.Total.balancedProductMk_act (g : Quiver.Total C)
    (z : {z : X × Y // p z.1 = q z.2}) (h : g.left = fiberProductAnchor p q z) :
    BalancedProduct.mk p q (act g z h) = BalancedProduct.mk p q z :=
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

variable {B : Type*} {a : X → B}

variable (q) in
/-- The map `[x, y] ↦ a x` on the balanced product induced by a map `a : X → B` that is invariant
under the action on `X`, for instance the projection of a principal action to its base. -/
def base (ha : ∀ (g : Quiver.Total C) (x : X) (h : g.left = p x), a (act g x h) = a x) :
    BalancedProduct p q → B :=
  lift (fun z ↦ a z.val.1) fun g z h ↦ by
    rw [g.coe_act_fiberProduct]
    exact ha g z.val.1 _

/-- The map to the base sends `[x, y]` to `a x`. -/
@[simp]
theorem base_mk (ha : ∀ (g : Quiver.Total C) (x : X) (h : g.left = p x), a (act g x h) = a x)
    (z : {z : X × Y // p z.1 = q z.2}) : base q ha (mk p q z) = a z.val.1 :=
  (rfl)

variable (hP : IsPrincipal p a)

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
  isPrincipal_quotientMk fun g z h hz ↦ by
    rw [fiberProductAnchor_eq_fst]
    exact (hP.act_eq_self_iff (h.trans (fiberProductAnchor_eq_fst z))).1 <|
      (congrArg Prod.fst (g.coe_act_fiberProduct _ h)).symm.trans (congrArg (fun z ↦ z.val.1) hz)

/-- The arrow carrying a point `(x, y)` of the fibre product to a point `(x', y')` of the same orbit
is the arrow carrying `x` to `x'`. -/
theorem div_fiberProduct {z z' : {z : X × Y // p z.1 = q z.2}}
    (h : BalancedProduct.mk p q z = BalancedProduct.mk p q z') :
    (hP.fiberProduct q).div h =
      hP.div (show a z.val.1 = a z'.val.1 by
        simpa only [BalancedProduct.base_mk] using
          congrArg (BalancedProduct.base q hP.apply_act) h) := by
  refine (hP.eq_div_iff _).2
    ⟨((hP.fiberProduct q).div_left h).trans (fiberProductAnchor_eq_fst z), ?_⟩
  exact (congrArg Prod.fst (Quiver.Total.coe_act_fiberProduct _ _ _)).symm.trans
    (congrArg (fun z ↦ z.val.1) ((hP.fiberProduct q).act_div h))

end IsPrincipal

/-! ### Slices -/

section Slice

variable {S : Type*} (p : X → C) (q : Y → C) (σ : S → X)

omit [Category C] [IsGroupoid C] in
/-- The map `(s, y) ↦ (σ s, y)` induced by a map `σ : S → X` from the slice
`{(s, y) | p (σ s) = q y}` to the fibre product `X ×_C Y`. It is injective when `σ` is. -/
abbrev sliceInclusion (w : {w : S × Y // p (σ w.1) = q w.2}) : {z : X × Y // p z.1 = q z.2} :=
  Function.mapPullback (f₁ := fun s ↦ p (σ s)) (g₁ := q) σ id id rfl rfl w

omit [Category C] [IsGroupoid C] in
/-- The map induced by `σ` from its slice to the fibre product sends `(s, y)` to `(σ s, y)`. -/
@[simp]
theorem coe_sliceInclusion (w : {w : S × Y // p (σ w.1) = q w.2}) :
    (sliceInclusion p q σ w).val = (σ w.val.1, w.val.2) :=
  (rfl)

variable [GroupoidAction C p] [GroupoidAction C q]

/-- The **slice map** `(s, y) ↦ [σ s, y]` of a map `σ : S → X`, from the slice
`{(s, y) | p (σ s) = q y}` to the balanced product. -/
def sliceMap (w : {w : S × Y // p (σ w.1) = q w.2}) : BalancedProduct p q :=
  BalancedProduct.mk p q (sliceInclusion p q σ w)

/-- The slice map sends `(s, y)` to the class of `(σ s, y)`. -/
@[simp]
theorem sliceMap_apply (w : {w : S × Y // p (σ w.1) = q w.2}) :
    sliceMap p q σ w = BalancedProduct.mk p q (sliceInclusion p q σ w) :=
  (rfl)

variable {p} in
/-- **The image of a slice**: if the fibres of `a` are the orbits of the action on `X`, which need
not be free, then the values of the slice map of `σ` are the classes `[x, y]` with `a x` in the
range of `a ∘ σ`. -/
theorem range_sliceMap {B : Type*} {a : X → B}
    (ha : ∀ (g : Quiver.Total C) (x : X) (h : g.left = p x), a (act g x h) = a x)
    (horb : ∀ x x', a x = a x' → orbitSetoid p x x') :
    Set.range (sliceMap p q σ) = BalancedProduct.base q ha ⁻¹' Set.range (a ∘ σ) := by
  ext b
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective b
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w.val.1, by simpa using congrArg (BalancedProduct.base q ha) hw⟩
  · rintro ⟨s, hs⟩
    obtain ⟨g, hg, hgs⟩ := orbitSetoid_iff.1 (horb z.val.1 (σ s) (by simpa using hs.symm))
    exact ⟨⟨(s, act g z.val.2 (hg.trans z.property)),
        (congrArg p hgs).symm.trans ((p_act g _ hg).trans (p_act g _ _).symm)⟩,
      (sliceMap_apply p q σ _).trans (BalancedProduct.mk_eq_mk_iff.2 ⟨g, hg, hgs, rfl⟩).symm⟩

end Slice

namespace IsPrincipal

variable {S : Type*} {p : X → C} {q : Y → C} [GroupoidAction C p] [GroupoidAction C q]
  {B : Type*} {a : X → B} (hP : IsPrincipal p a) (σ : S → X)

omit [IsGroupoid C] in
/-- The coordinates `(s, g · y)` in the slice of `σ` of a point `(x, y)` of the fibre product with
`a x = a (σ s)`, where `g` is the arrow carrying `x` to `σ s`. -/
def sliceCoord (z : {z : X × Y // p z.1 = q z.2}) (s : S) (h : a z.val.1 = a (σ s)) :
    {w : S × Y // p (σ w.1) = q w.2} :=
  ⟨(s, act (hP.div h) z.val.2 ((hP.div_left h).trans z.property)),
    (hP.div_right h).symm.trans (p_act _ _ _).symm⟩

omit [IsGroupoid C] in
/-- The coordinates in a slice of `(x, y)` are `(s, g · y)`, where `g` is the arrow carrying `x` to
`σ s`. -/
@[simp]
theorem coe_sliceCoord (z : {z : X × Y // p z.1 = q z.2}) (s : S) (h : a z.val.1 = a (σ s)) :
    (hP.sliceCoord σ z s h).val =
      (s, act (hP.div h) z.val.2 ((hP.div_left h).trans z.property)) :=
  (rfl)

omit [IsGroupoid C] in
/-- The coordinates in a slice of a point of the slice are the point itself. -/
@[simp]
theorem sliceCoord_sliceInclusion (w : {w : S × Y // p (σ w.1) = q w.2}) :
    hP.sliceCoord σ (sliceInclusion p q σ w) w.val.1
      (congrArg (fun z ↦ a z.1) (coe_sliceInclusion p q σ w)) = w :=
  Subtype.ext <| Prod.ext rfl <|
    (act_congr (p := q) ((hP.div_self (σ w.val.1)).trans (by rw [w.property])) rfl _ rfl).trans
      (act_unit (p := q) w.val.2)

/-- **The slice map in coordinates**: a point `w = (s, y')` of the slice of `σ` parametrises the
class of `z = (x, y)` exactly when `a x = a (σ s)` and `w` is the coordinate of `z`. -/
theorem sliceMap_eq_mk_iff {w : {w : S × Y // p (σ w.1) = q w.2}}
    {z : {z : X × Y // p z.1 = q z.2}} :
    sliceMap p q σ w = BalancedProduct.mk p q z ↔
      ∃ h : a z.val.1 = a (σ w.val.1), hP.sliceCoord σ z w.val.1 h = w := by
  rw [sliceMap_apply, eq_comm, BalancedProduct.mk_eq_mk_iff_of_isPrincipal hP]
  refine exists_congr fun h ↦ ⟨fun h₂ ↦ Subtype.ext (Prod.ext rfl h₂), fun h₂ ↦ ?_⟩
  exact (congrArg Prod.snd (hP.coe_sliceCoord σ z w.val.1 h)).symm.trans
    (congrArg (fun w ↦ w.val.2) h₂)

/-- The coordinate of a point in a slice parametrises its class. -/
@[simp]
theorem mk_sliceInclusion_sliceCoord (z : {z : X × Y // p z.1 = q z.2}) (s : S)
    (h : a z.val.1 = a (σ s)) :
    BalancedProduct.mk p q (sliceInclusion p q σ (hP.sliceCoord σ z s h)) =
      BalancedProduct.mk p q z :=
  (hP.sliceMap_eq_mk_iff σ).2 ⟨h, rfl⟩

/-- **The image of a slice**, for a principal action over `a`: the values of the slice map of `σ`
are the classes `[x, y]` with `a x` in the range of `a ∘ σ`. -/
theorem range_sliceMap :
    Set.range (sliceMap p q σ) =
      BalancedProduct.base q hP.apply_act ⁻¹' Set.range (a ∘ σ) :=
  GroupoidAction.range_sliceMap q σ hP.apply_act fun _ _ h ↦
    orbitSetoid_iff.2 (hP.apply_eq_apply_iff.1 h)

variable {σ} in
include hP in
/-- The slice map of `σ` is injective when `a ∘ σ` is, for instance for a section `σ` of `a` over a
subset of `B`. -/
theorem sliceMap_injective (hσ : Function.Injective (a ∘ σ)) :
    Function.Injective (sliceMap p q σ) := by
  rintro ⟨⟨s, y⟩, hw⟩ ⟨⟨s', y'⟩, hw'⟩ h
  obtain ⟨h₁, h₂⟩ := (hP.sliceMap_eq_mk_iff σ).1 (h.trans (sliceMap_apply p q σ _))
  obtain rfl : s' = s := hσ h₁
  exact h₂.symm.trans (hP.sliceCoord_sliceInclusion σ _)

end IsPrincipal

end GroupoidAction

end TauCeti
