/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Rel
public import Mathlib.Order.Setoid.Basic

/-!
# Setoid helpers

This file records small generic additions to Mathlib's `Setoid` API.

## Main declarations

* `TauCeti.Quotient.congrRight_mk`: `Quotient.congrRight` sends the class of `x` under `r` to
  the class of `x` under `r'`.
* `TauCeti.Setoid.map_of_le_mk`: the quotient map induced by a setoid inequality sends a
  representative to the same representative in the larger quotient.
* `TauCeti.Setoid.quotientKerEquivRange_mk`, `TauCeti.Setoid.quotientKerEquivRange_symm_mk`, and
  `TauCeti.Setoid.quotientKerEquivRange_symm_rangeFactorization`: Mathlib's
  `Setoid.quotientKerEquivRange` sends `⟦x⟧` to `⟨f x, Set.mem_range_self x⟩` and back (on both
  subtype elements and `Set.rangeFactorization`).
* `Setoid.comapQuotientEquiv_mk`, `Setoid.comapQuotientEquiv_symm_mk`, and
  `Setoid.comapQuotientEquiv_symm_rangeFactorization`: Mathlib's `Setoid.comapQuotientEquiv`
  sends `⟦x⟧` to `⟨Quotient.mk s (f x), Set.mem_range_self (f := @Quotient.mk'' _ s ∘ f) x⟩`
  and back (on both subtype elements and `Set.rangeFactorization`).
* `Setoid.comapValQuotientEquiv`, `Setoid.comapValQuotientEquiv_mk`,
  `Setoid.comapValQuotientEquiv_symm_mk`, and
  `Setoid.comapValQuotientEquiv_symm_imageFactorization`: the quotient of `K` by the restricted
  setoid `s.comap (↑)` is in bijection with the image `Quotient.mk s '' K` of `K` in `Quotient s`,
  sending `⟦x⟧` to `⟨Quotient.mk s x.val, Set.mem_image_of_mem (Quotient.mk s) x.property⟩` and
  back (on both subtype elements and `Set.imageFactorization`).
* `Setoid.ofPred_rel_eq_iff`: two elements have the same class exactly when they are related.
* `Setoid.map_of_le_surjective`: the quotient map induced by a setoid inequality is surjective.
* `Setoid.preimage_image_quotientMk_eq_relPreimage` and `Setoid.preimage_image_quotientMk`: the
  saturation of a set described via `SetRel.preimage` and via the projections of the graph subtype.
* `Setoid.preimage_image_quotientMk_setOfPred_rel`: every equivalence class `{y | r x y}` is
  saturated under `Quotient.mk r`.
* `Quotient.congrRight_mk`, `Quotient.rel_out_congrRight_out`: `Quotient.congrRight` sends the
  class of `a` to the class of `a`, so a representative and the representative of its image are
  related.
-/

public section

namespace TauCeti

namespace Quotient

/-- Mathlib's `Quotient.congrRight` sends the equivalence class of `x` under `r` to the class of
`x` under `r'`. -/
@[simp]
theorem congrRight_mk {α : Sort*} {r r' : Setoid α}
    (eq : ∀ a₁ a₂, r a₁ a₂ ↔ r' a₁ a₂) (x : α) :
    _root_.Quotient.congrRight eq (_root_.Quotient.mk r x) = _root_.Quotient.mk r' x := by
  rw [_root_.Quotient.congrRight, Quot.congrRight]
  exact Quot.congr_mk (Equiv.refl α) eq x

end Quotient

namespace Setoid

/-- The quotient map induced by a setoid inequality sends a representative to the same
representative in the larger quotient. -/
@[simp]
lemma map_of_le_mk {α : Type*} {s t : Setoid α} (h : s ≤ t) (x : α) :
    _root_.Setoid.map_of_le h (Quotient.mk'' x : Quotient s) =
      (Quotient.mk'' x : Quotient t) :=
  Quotient.map'_mk'' id h x

/-- Mathlib's `Setoid.quotientKerEquivRange` sends the equivalence class `⟦x⟧` to
`⟨f x, Set.mem_range_self x⟩` in `Set.range f`. -/
@[simp]
theorem quotientKerEquivRange_mk {α β : Type*} (f : α → β) (x : α) :
    _root_.Setoid.quotientKerEquivRange f ⟦x⟧ = ⟨f x, Set.mem_range_self x⟩ := by
  apply Subtype.ext
  simp [_root_.Setoid.quotientKerEquivRange, _root_.Setoid.quotientKerEquivRangeKerLift]

/-- The inverse of `Setoid.quotientKerEquivRange` sends the range point represented by `x : α`
back to `⟦x⟧`. -/
@[simp]
theorem quotientKerEquivRange_symm_mk {α β : Type*} (f : α → β) (x : α)
    (hx : f x ∈ Set.range f) :
    (_root_.Setoid.quotientKerEquivRange f).symm ⟨f x, hx⟩ = ⟦x⟧ := by
  simp [Equiv.symm_apply_eq]

/-- `TauCeti.Setoid.quotientKerEquivRange_symm_mk` stated with `Set.rangeFactorization`. -/
@[simp]
theorem quotientKerEquivRange_symm_rangeFactorization {α β : Type*} (f : α → β) (x : α) :
    (_root_.Setoid.quotientKerEquivRange f).symm (Set.rangeFactorization f x) = ⟦x⟧ := by
  have h : Set.rangeFactorization f x = ⟨f x, Set.mem_range_self x⟩ :=
    Subtype.ext (Set.rangeFactorization_coe f x)
  rw [h, quotientKerEquivRange_symm_mk]

end Setoid

end TauCeti

namespace Setoid

/-- Mathlib's `Setoid.comapQuotientEquiv` sends the equivalence class `⟦x⟧` to the class of
`f x` in `Set.range (@Quotient.mk'' _ s ∘ f)`. -/
@[simp]
theorem comapQuotientEquiv_mk {α β : Type*} (s : Setoid β) (f : α → β) (x : α) :
    comapQuotientEquiv f s ⟦x⟧ =
      ⟨Quotient.mk s (f x), Set.mem_range_self (f := @Quotient.mk'' _ s ∘ f) x⟩ := by
  apply Subtype.ext
  simp [comapQuotientEquiv]

/-- The inverse of `Setoid.comapQuotientEquiv` sends the range point represented by `x : α`
back to `⟦x⟧`. -/
@[simp]
theorem comapQuotientEquiv_symm_mk {α β : Type*} (s : Setoid β) (f : α → β) (x : α)
    (hx : Quotient.mk s (f x) ∈ Set.range (@Quotient.mk'' _ s ∘ f)) :
    (comapQuotientEquiv f s).symm ⟨Quotient.mk s (f x), hx⟩ = ⟦x⟧ := by
  simp [Equiv.symm_apply_eq]

/-- `Setoid.comapQuotientEquiv_symm_mk` stated with `Set.rangeFactorization`. -/
@[simp]
theorem comapQuotientEquiv_symm_rangeFactorization {α β : Type*} (s : Setoid β) (f : α → β)
    (x : α) :
    (comapQuotientEquiv f s).symm (Set.rangeFactorization (@Quotient.mk'' _ s ∘ f) x) = ⟦x⟧ := by
  have h : Set.rangeFactorization (@Quotient.mk'' _ s ∘ f) x =
      ⟨Quotient.mk s (f x), Set.mem_range_self (f := @Quotient.mk'' _ s ∘ f) x⟩ :=
    Subtype.ext ((Set.rangeFactorization_coe _ x).trans
      (congrFun (Quotient.mk''_eq_mk (s := s)) (f x)))
  rw [h, comapQuotientEquiv_symm_mk]

/-- Specializes Mathlib's `Setoid.comapQuotientEquiv` to the subtype inclusion `(↑) : K → α`,
identifying the type of equivalence classes of `K` under the restriction `s.comap (↑)` with the
image `Quotient.mk s '' K` of `K` in `Quotient s`. -/
noncomputable def comapValQuotientEquiv {α : Type*} (s : Setoid α) (K : Set α) :
    Quotient (s.comap ((↑) : K → α)) ≃ Quotient.mk s '' K :=
  (comapQuotientEquiv _ _).trans
    (Set.equivOfEq (by rw [Quotient.mk''_eq_mk, Set.range_comp, Subtype.range_coe]))

/-- `Setoid.comapValQuotientEquiv` sends the equivalence class of `x : K` to `Quotient.mk s x.val`
in `Quotient.mk s '' K`. -/
@[simp]
theorem comapValQuotientEquiv_mk {α : Type*} (s : Setoid α) (K : Set α) (x : K) :
    comapValQuotientEquiv s K ⟦x⟧ =
      ⟨Quotient.mk s x.val, Set.mem_image_of_mem (Quotient.mk s) x.property⟩ := by
  apply Subtype.ext
  simp [comapValQuotientEquiv]

/-- The inverse of `Setoid.comapValQuotientEquiv` sends the image point represented by `x : K`
back to `⟦x⟧`. -/
@[simp]
theorem comapValQuotientEquiv_symm_mk {α : Type*} (s : Setoid α) (K : Set α) (x : K)
    (hx : Quotient.mk s x.val ∈ Quotient.mk s '' K) :
    (comapValQuotientEquiv s K).symm ⟨Quotient.mk s x.val, hx⟩ = ⟦x⟧ := by
  simp [Equiv.symm_apply_eq]

/-- `Setoid.comapValQuotientEquiv_symm_mk` stated with `Set.imageFactorization`. -/
@[simp]
theorem comapValQuotientEquiv_symm_imageFactorization {α : Type*} (s : Setoid α) (K : Set α)
    (x : K) :
    (comapValQuotientEquiv s K).symm (Set.imageFactorization (Quotient.mk s) K x) = ⟦x⟧ := by
  have h : Set.imageFactorization (Quotient.mk s) K x =
      ⟨Quotient.mk s x.val, Set.mem_image_of_mem (Quotient.mk s) x.property⟩ :=
    Subtype.ext (congrFun Set.imageFactorization_eq x)
  rw [h, comapValQuotientEquiv_symm_mk]

/-- Two elements have the same class exactly when they are related. -/
theorem ofPred_rel_eq_iff {α : Type*} {r : Setoid α} {x y : α} :
    {z | r z x} = {z | r z y} ↔ r x y :=
  ⟨fun h => (Set.ext_iff.mp h x).mp (r.refl' x), fun h =>
    Set.ext fun _ => ⟨fun hx => r.trans' hx h, fun hy => r.trans' hy (r.symm' h)⟩⟩

/-- The quotient map induced by a setoid inequality is surjective: every class of the coarser
setoid is the image of the class of any of its representatives. -/
theorem map_of_le_surjective {α : Type*} {s t : Setoid α} (h : s ≤ t) :
    Function.Surjective (map_of_le h) :=
  Quotient.map_surjective _ Function.surjective_id

/-- The saturation `Quotient.mk r ⁻¹' (Quotient.mk r '' s)` of a set `s`, the set of points related
to a point of `s`, is the preimage of `s` under the graph of `r`. -/
theorem preimage_image_quotientMk_eq_relPreimage {α : Type*} (r : Setoid α) (s : Set α) :
    Quotient.mk r ⁻¹' (Quotient.mk r '' s) = SetRel.preimage {p : α × α | r p.1 p.2} s := by
  ext x
  simp only [Set.mem_preimage, Set.mem_image, Quotient.eq, SetRel.mem_preimage, Set.mem_ofPred_eq]
  exact exists_congr fun y ↦ and_congr_right fun _ ↦ ⟨r.symm, r.symm⟩

/-- The saturation `Quotient.mk r ⁻¹' (Quotient.mk r '' s)` of a set `s` is the image under the
second projection of the inverse image of `s` under the first projection of the graph of `r`. -/
theorem preimage_image_quotientMk {α : Type*} (r : Setoid α) (s : Set α) :
    Quotient.mk r ⁻¹' (Quotient.mk r '' s) =
      (fun q : {q : α × α // r q.1 q.2} ↦ q.val.2) ''
        ((fun q : {q : α × α // r q.1 q.2} ↦ q.val.1) ⁻¹' s) := by
  ext x
  constructor
  · rintro ⟨y, hys, hyx⟩
    exact ⟨⟨(y, x), Quotient.exact hyx⟩, hys, rfl⟩
  · rintro ⟨⟨⟨y, _⟩, hyx⟩, hys, rfl⟩
    exact ⟨y, hys, Quotient.sound hyx⟩

/-- Every equivalence class `{y : α | r x y}` is saturated under `Quotient.mk r`. -/
@[simp]
theorem preimage_image_quotientMk_setOfPred_rel {α : Type*} (r : Setoid α) (x : α) :
    Quotient.mk r ⁻¹' (Quotient.mk r '' {y : α | r x y}) = {y : α | r x y} := by
  ext y
  simp only [Set.mem_preimage, Set.mem_image, Set.mem_ofPred_eq, Quotient.eq]
  exact ⟨fun ⟨z, hxz, hzy⟩ ↦ r.trans hxz hzy, fun hxy ↦ ⟨y, hxy, r.refl y⟩⟩

end Setoid

namespace Quotient

variable {α : Type*} {r r' : Setoid α} (e : ∀ a b, r a b ↔ r' a b)

/-- `Quotient.congrRight` sends the class of `a` to the class of `a`. -/
@[simp]
theorem congrRight_mk (a : α) :
    Quotient.congrRight e (Quotient.mk'' a : Quotient r) = (Quotient.mk'' a : Quotient r') :=
  rfl

/-- The representative of a class and the representative of its image under
`Quotient.congrRight` are related by the target relation. -/
theorem rel_out_congrRight_out (q : Quotient r) : r' q.out (Quotient.congrRight e q).out := by
  refine Quotient.exact' ?_
  rw [Quotient.out_eq', ← congrRight_mk e, Quotient.out_eq']

end Quotient
