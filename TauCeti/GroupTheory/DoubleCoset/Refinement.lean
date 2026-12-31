/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.DoubleCoset.Fiber
public import TauCeti.GroupTheory.DoubleCoset.Map
public import TauCeti.RepresentationTheory.Induction.Mackey.Subgroup
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.Coset.Card

/-!
# Fibres of class-set refinement

Let `Γ` and `U' ≤ U` be subgroups of a group `G`. Shrinking the level from `U` to `U'` refines
the class set: the map `Γ \ G / U' → Γ \ G / U`, `Γ g U' ↦ Γ g U`, is
`DoubleCoset.quotientMapOfLERight`, and it is surjective. This file describes its fibres.

For `x : G` let `Γ_x = U ∩ x⁻¹ Γ x`, the subgroup `TauCeti.mackeySubgroup x⁻¹ Γ U`, read inside
`U`. The fibre over `Γ x U` is in bijection with the double cosets `Γ_x \ U / U'`, through
`Γ_x u U' ↦ Γ x u U'` (`DoubleCoset.quotientEquivFiberQuotientMapOfLERight`). No topology or
finiteness enters. The fibres are finite when `U'` has finite index in `U`, and summing their
sizes counts the refined class set:

`#(Γ \ G / U') = ∑_{[x] ∈ Γ \ G / U} #(Γ_x \ U / U')`.

When every `Γ_x` lies in the normal core of `U'` in `U`, every fibre has `[U : U']` elements and
`#(Γ \ G / U') = [U : U'] · #(Γ \ G / U)`.

For quaternionic and other algebraic modular forms, `G` is the group of finite-adelic points, `Γ`
the rational points and `U' ≤ U` compact open levels; then the formulas compute the class number
at level `U'` from the classes at level `U` and their stabilisers `Γ_x`. The same fibres appear in
orbit-space form in `TauCeti.GroupTheory.DoubleCoset.Fiber`, for the action of `U` on `G ⧸ Γ`;
the two counting formulas are carried over from there along
`TauCeti.doubleCosetQuotientEquivOrbitRelQuotient`.

## Main definitions

* `DoubleCoset.quotientEquivFiberQuotientMapOfLERight`: the bijection
  `Γ_x \ U / U' ≃ {q : Γ \ G / U' // q ↦ Γ x U}`.

## Main statements

* `DoubleCoset.quotientMapOfLERight_eq_mk_iff`: the fibre over `Γ x U` consists of the classes
  `Γ x u U'` with `u ∈ U`.
* `DoubleCoset.finite_fiber_quotientMapOfLERight`: the fibres are finite when `[U : U']` is.
* `DoubleCoset.natCard_quotient_eq_finsum`: the refined class number is the sum of the sizes of
  the double-coset spaces `Γ_x \ U / U'` over representatives `x` of `Γ \ G / U`.
* `DoubleCoset.mul_natCard_quotient_le`: a uniform lower bound on fibre sizes gives a lower
  bound on the refined class number.
* `DoubleCoset.natCard_quotient_eq_relIndex_mul`: if every `Γ_x` acts trivially on `U ⧸ U'`, the
  refined class number is `[U : U']` times the class number.
* `Subgroup.ncard_image_mk_inter_mul`: for `W ≤ U ≤ U'`, the part of the double coset `M U` in `U'`
  consists of `[M ∩ U' : M ∩ U] [U : W]` left cosets of `W`.
-/

public section

open TauCeti

namespace DoubleCoset

variable {G : Type*} [Group G] (Γ : Subgroup G) {U' U : Subgroup G} (h : U' ≤ U)

/-- The fibre of the refinement map over `Γ x U` consists of the classes `Γ x u U'` with
`u ∈ U`. -/
theorem quotientMapOfLERight_eq_mk_iff {q : Quotient (Γ : Set G) U'} {x : G} :
    quotientMapOfLERight Γ h q = mk Γ U x ↔ ∃ u ∈ U, q = mk Γ U' (x * u) := by
  induction q using Quotient.inductionOn with | h g => ?_
  rw [quotientMapOfLERight_apply_mk, eq]
  constructor
  · rintro ⟨γ, hγ, u, hu, rfl⟩
    exact ⟨u⁻¹, U.inv_mem hu, eq.mpr ⟨γ, hγ, 1, U'.one_mem, by group⟩⟩
  · rintro ⟨u, hu, hq⟩
    obtain ⟨γ, hγ, v, hv, hxu⟩ := eq.mp hq
    exact ⟨γ, hγ, v * u⁻¹, U.mul_mem (h hv) (U.inv_mem hu), by rw [← mul_assoc, ← hxu]; group⟩

include h in
/-- Two classes `Γ x u U'` and `Γ x v U'` with `u, v ∈ U` agree exactly when `u` and `v` lie in
one double coset of `Γ_x = U ∩ x⁻¹ Γ x` and `U'` inside `U`. -/
theorem mk_mul_eq_mk_mul_iff (x : G) (u v : U) :
    mk Γ U' (x * u) = mk Γ U' (x * v) ↔
      mk ((mackeySubgroup x⁻¹ Γ U).subgroupOf U) (U'.subgroupOf U) u =
        mk ((mackeySubgroup x⁻¹ Γ U).subgroupOf U) (U'.subgroupOf U) v := by
  rw [eq, eq]
  constructor
  · rintro ⟨γ, hγ, w, hw, hv⟩
    -- `v = (x⁻¹ γ x) u w`, and `x⁻¹ γ x = v w⁻¹ u⁻¹` lies in `U`.
    have hv' : (v : G) = x⁻¹ * γ * x * u * w := by rw [← mul_right_inj x, hv]; group
    have hU : x⁻¹ * γ * x ∈ U := by
      rw [show x⁻¹ * γ * x = v * w⁻¹ * (u : G)⁻¹ by rw [hv']; group]
      exact U.mul_mem (U.mul_mem v.property (U.inv_mem (h hw))) (U.inv_mem u.property)
    refine ⟨⟨x⁻¹ * γ * x, hU⟩, ?_, ⟨w, h hw⟩, Subgroup.mem_subgroupOf.mpr hw, Subtype.ext ?_⟩
    · rw [Subgroup.mem_subgroupOf, mem_mackeySubgroup_iff, inv_inv]
      exact ⟨hU, by convert hγ using 1; group⟩
    · rw [Subgroup.coe_mul, Subgroup.coe_mul]
      exact hv'
  · rintro ⟨a, ha, b, hb, rfl⟩
    rw [Subgroup.mem_subgroupOf, mem_mackeySubgroup_iff, inv_inv] at ha
    refine ⟨x * a * x⁻¹, ha.2, b, Subgroup.mem_subgroupOf.mp hb, ?_⟩
    rw [Subgroup.coe_mul, Subgroup.coe_mul]
    group

/-- **Fibres of class-set refinement.** For `U' ≤ U` and `x : G`, the fibre of
`Γ \ G / U' → Γ \ G / U` over `Γ x U` is in bijection with the double cosets `Γ_x \ U / U'`,
where `Γ_x = U ∩ x⁻¹ Γ x`, through `Γ_x u U' ↦ Γ x u U'`. -/
noncomputable def quotientEquivFiberQuotientMapOfLERight (x : G) :
    Quotient ((mackeySubgroup x⁻¹ Γ U).subgroupOf U : Set U) (U'.subgroupOf U) ≃
      {q : Quotient (Γ : Set G) U' // quotientMapOfLERight Γ h q = mk Γ U x} :=
  Equiv.ofBijective
    (fun p ↦ ⟨Quotient.lift (fun u : U ↦ mk Γ U' (x * u))
      (fun u v huv ↦ (mk_mul_eq_mk_mul_iff Γ h x u v).mpr (Quotient.sound huv)) p, by
        induction p using Quotient.inductionOn with | h u => ?_
        exact (quotientMapOfLERight_eq_mk_iff Γ h).mpr ⟨u, u.property, rfl⟩⟩)
    ⟨fun p p' hpp' ↦ by
      induction p using Quotient.inductionOn with | h u => ?_
      induction p' using Quotient.inductionOn with | h v => ?_
      exact (mk_mul_eq_mk_mul_iff Γ h x u v).mp (congrArg Subtype.val hpp'),
    fun q ↦ by
      obtain ⟨u, hu, hq⟩ := (quotientMapOfLERight_eq_mk_iff Γ h).mp q.property
      exact ⟨mk _ _ ⟨u, hu⟩, Subtype.ext hq.symm⟩⟩

/-- The fibre bijection sends `Γ_x u U'` to `Γ x u U'`. -/
@[simp]
theorem quotientEquivFiberQuotientMapOfLERight_apply_mk (x : G) (u : U) :
    (quotientEquivFiberQuotientMapOfLERight Γ h x (mk _ _ u) : Quotient (Γ : Set G) U') =
      mk Γ U' (x * u) :=
  (rfl)

/-- The inverse fibre bijection sends `Γ x u U'` to `Γ_x u U'`. -/
@[simp]
theorem quotientEquivFiberQuotientMapOfLERight_symm_apply_mk (x : G) (u : U)
    (hq : quotientMapOfLERight Γ h (mk Γ U' (x * u)) = mk Γ U x) :
    (quotientEquivFiberQuotientMapOfLERight Γ h x).symm ⟨mk Γ U' (x * u), hq⟩ = mk _ _ u := by
  rw [Equiv.symm_apply_eq]
  exact Subtype.ext (quotientEquivFiberQuotientMapOfLERight_apply_mk Γ h x u).symm

/-- Changing the representative `x` of `Γ x U` to `γ x u`, with `γ ∈ Γ` and `u ∈ U`, changes the
fibre bijection by left multiplication by `u` on `U ⧸ U'`. -/
theorem quotientEquivFiberQuotientMapOfLERight_mul_mul_apply_mk {γ : G} (hγ : γ ∈ Γ) (x : G)
    (u v : U) :
    (quotientEquivFiberQuotientMapOfLERight Γ h (γ * x * u) (mk _ _ v) :
        Quotient (Γ : Set G) U') =
      quotientEquivFiberQuotientMapOfLERight Γ h x (mk _ _ (u * v)) := by
  simp only [quotientEquivFiberQuotientMapOfLERight_apply_mk, Subgroup.coe_mul]
  exact eq.mpr ⟨γ⁻¹, Γ.inv_mem hγ, 1, U'.one_mem, by group⟩

/-- The fibre bijections are natural in the smaller level: for `U'' ≤ U' ≤ U`, refining
`Γ_x \ U / U'' → Γ_x \ U / U'` corresponds to refining `Γ \ G / U'' → Γ \ G / U'`. -/
theorem quotientEquivFiberQuotientMapOfLERight_quotientMapOfLERight {U'' : Subgroup G}
    (h' : U'' ≤ U') (x : G)
    (p : Quotient ((mackeySubgroup x⁻¹ Γ U).subgroupOf U : Set U) (U''.subgroupOf U)) :
    (quotientEquivFiberQuotientMapOfLERight Γ h x
        (quotientMapOfLERight _ (Subgroup.subgroupOf_mono U h') p) : Quotient (Γ : Set G) U') =
      quotientMapOfLERight Γ h' (quotientEquivFiberQuotientMapOfLERight Γ (h'.trans h) x p) := by
  induction p using Quotient.inductionOn with | h u => ?_
  simp only [quotientMapOfLERight_apply_mk, quotientEquivFiberQuotientMapOfLERight_apply_mk]

/-- The fibres of class-set refinement are finite when `U'` has finite index in `U`. -/
theorem finite_fiber_quotientMapOfLERight [U'.IsFiniteRelIndex U] (q : Quotient (Γ : Set G) U) :
    Finite {p : Quotient (Γ : Set G) U' // quotientMapOfLERight Γ h p = q} := by
  induction q using Quotient.inductionOn with
  | h x => exact .of_equiv _ (quotientEquivFiberQuotientMapOfLERight Γ h x)

include h in
/-- **The refined class number.** If `U'` has finite index in `U`, then for any representatives
`c q` of the classes `q ∈ Γ \ G / U`,
`#(Γ \ G / U') = ∑_q #(Γ_{c q} \ U / U')`, where `Γ_x = U ∩ x⁻¹ Γ x`. With the convention
`Nat.card = 0` for infinite types, both sides vanish when `Γ \ G / U` is infinite. -/
theorem natCard_quotient_eq_finsum [U'.IsFiniteRelIndex U] (c : Quotient (Γ : Set G) U → G)
    (hc : ∀ q, mk Γ U (c q) = q) :
    Nat.card (Quotient (Γ : Set G) U') =
      ∑ᶠ q, Nat.card
        (Quotient ((mackeySubgroup (c q)⁻¹ Γ U).subgroupOf U : Set U) (U'.subgroupOf U)) := by
  let e := doubleCosetQuotientEquivOrbitRelQuotient Γ U
  rw [Nat.card_congr (doubleCosetQuotientEquivOrbitRelQuotient Γ U'),
    natCard_orbitRelQuotient_eq_finsum h (fun q ↦ (((c (e.symm q))⁻¹ : G) : G ⧸ Γ)) fun q ↦ by
      rw [← doubleCosetQuotientEquivOrbitRelQuotient_mk Γ U, hc, Equiv.apply_symm_apply],
    ← finsum_comp_equiv e]
  refine finsum_congr fun q ↦ ?_
  -- Both summands count the fibre over `q`, in orbit-space and in double-coset form.
  rw [Equiv.symm_apply_apply, ← card_fiber_orbitRel_map_eq_card_stabilizerOrbitRelQuotient h,
    Nat.card_congr (quotientEquivFiberQuotientMapOfLERight Γ h (c q))]
  refine Nat.card_congr
    ((doubleCosetQuotientEquivOrbitRelQuotient Γ U').subtypeEquiv fun p ↦ ?_).symm
  induction p using Quotient.inductionOn with | h g => ?_
  rw [quotientMapOfLERight_apply_mk, doubleCosetQuotientEquivOrbitRelQuotient_mk,
    TauCeti.Setoid.map_of_le_mk, orbitRel_mk_inv_eq_iff_doubleCoset_mk_eq]

include h in
/-- If each `Γ_x \ U / U'` has cardinality at least `m`, refinement multiplies the class
number by at least `m`. For positive `m` the bound on `Nat.card` forces every fibre to be
finite, even if `U'` has infinite index in `U`. -/
theorem mul_natCard_quotient_le {m : ℕ}
    (hm : ∀ x : G, m ≤ Nat.card
      (Quotient ((mackeySubgroup x⁻¹ Γ U).subgroupOf U : Set U) (U'.subgroupOf U))) :
    m * Nat.card (Quotient (Γ : Set G) U) ≤ Nat.card (Quotient (Γ : Set G) U') := by
  obtain rfl | hmpos := Nat.eq_zero_or_pos m
  · simp
  have hfiber (q : Quotient (Γ : Set G) U) :
      m ≤ Nat.card {p : Quotient (Γ : Set G) U' // quotientMapOfLERight Γ h p = q} := by
    induction q using Quotient.inductionOn with | h x => ?_
    rw [← Nat.card_congr (quotientEquivFiberQuotientMapOfLERight Γ h x)]
    exact hm x
  cases finite_or_infinite (Quotient (Γ : Set G) U) with
  | inr hInf => simp [Nat.card_eq_zero_of_infinite]
  | inl hFin =>
    let := Fintype.ofFinite (Quotient (Γ : Set G) U)
    have hfinite (q : Quotient (Γ : Set G) U) :=
      (Nat.card_pos_iff.mp (hmpos.trans_le (hfiber q))).2
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (quotientMapOfLERight Γ h)), Nat.card_sigma]
    calc
      _ = ∑ _q : Quotient (Γ : Set G) U, m := by simp [Nat.card_eq_fintype_card, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun q _ ↦ hfiber q

/-- If `Γ_x = U ∩ x⁻¹ Γ x` lies in the normal core of `U'` in `U`, so that it acts trivially on
`U ⧸ U'`, the fibre of class-set refinement over `Γ x U` has `[U : U']` elements. -/
theorem natCard_fiber_quotientMapOfLERight_of_le_normalCore (x : G)
    (hx : (mackeySubgroup x⁻¹ Γ U).subgroupOf U ≤ (U'.subgroupOf U).normalCore) :
    Nat.card {q : Quotient (Γ : Set G) U' // quotientMapOfLERight Γ h q = mk Γ U x} =
      U'.relIndex U := by
  rw [← Nat.card_congr (quotientEquivFiberQuotientMapOfLERight Γ h x),
    Nat.card_congr (quotientEquivOfLENormalCore hx), Subgroup.relIndex, Subgroup.index_eq_card]

include h in
/-- **The refined class number at a level where the stabilisers act trivially.** If every
`Γ_x = U ∩ x⁻¹ Γ x` lies in the normal core of `U'` in `U`, then
`#(Γ \ G / U') = [U : U'] · #(Γ \ G / U)`. No finiteness is assumed: with the convention
`Nat.card = 0` for infinite types, both sides vanish when `Γ \ G / U` or `U ⧸ U'` is infinite. -/
theorem natCard_quotient_eq_relIndex_mul
    (hΓ : ∀ x, (mackeySubgroup x⁻¹ Γ U).subgroupOf U ≤ (U'.subgroupOf U).normalCore) :
    Nat.card (Quotient (Γ : Set G) U') = U'.relIndex U * Nat.card (Quotient (Γ : Set G) U) := by
  rw [Nat.card_congr (doubleCosetQuotientEquivOrbitRelQuotient Γ U'),
    Nat.card_congr (doubleCosetQuotientEquivOrbitRelQuotient Γ U)]
  refine natCard_orbitRelQuotient_eq_relIndex_mul h fun y ↦ ?_
  induction y using QuotientGroup.induction_on with | H g => ?_
  rw [stabilizer_eq_mackeySubgroup_subgroupOf]
  simpa using hΓ g⁻¹

end DoubleCoset

open scoped Pointwise in
/-- **Counting the cosets in a product of subgroups.** For `W ≤ U ≤ U'` and any subgroup `M`, the
set `U' ∩ M U` consists of `[M ∩ U' : M ∩ U] [U : W]` left cosets of `W`. -/
@[to_additive /-- For `W ≤ U ≤ U'` and any additive subgroup `M`, the set `U' ∩ (M + U)` consists of
`[M ∩ U' : M ∩ U] [U : W]` cosets of `W`. -/]
theorem Subgroup.ncard_image_mk_inter_mul {G : Type*} [Group G] (M : Subgroup G)
    {W U U' : Subgroup G} (hW : W ≤ U) (hU : U ≤ U') :
    (((↑) : G → G ⧸ W) '' (U' ∩ ((M : Set G) * (U : Set G)))).ncard =
      U.relIndex (M ⊓ U') * W.relIndex U := by
  rw [← Subgroup.inf_mul_assoc _ _ _ hU, Subgroup.ncard_image_mk_of_le ?_ hW,
    ← QuotientGroup.preimage_image_mk_eq_mul, Set.image_preimage_eq _ QuotientGroup.mk_surjective,
    Subgroup.ncard_image_mk_eq_relIndex, inf_comm]
  rintro _ ⟨m, hm, v, hv, rfl⟩ w hw
  exact ⟨m, hm, v * w, mul_mem hv hw, (mul_assoc _ _ _).symm⟩
