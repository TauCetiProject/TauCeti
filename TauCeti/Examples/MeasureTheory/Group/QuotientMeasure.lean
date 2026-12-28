/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.AxB
public import TauCeti.MeasureTheory.Group.QuotientMeasure.Discrete
public import TauCeti.MeasureTheory.Group.QuotientMeasure.Stages
public import TauCeti.MeasureTheory.Group.QuotientMeasure.Subgroup
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.GroupTheory.Coset.Basic

/-!
# Checks for Weil's quotient measures

Worked examples for `TauCeti/MeasureTheory/Group/QuotientMeasure/Subgroup.lean`.

* *`ℤ \ ℝ`* (`addQuotientMeasure_int_univ`, `addQuotientMeasure_two_smul_int_univ`). With Lebesgue
  measure on `ℝ` and counting measure on `ℤ`, the quotient measure has total mass `1`; with twice
  counting measure on `ℤ` it has total mass `1/2`. The measure of a set of cosets is the Lebesgue
  measure of its part over `(0, 1]` (`addQuotientMeasure_int_apply`), and Weil's formula reads
  `∫_{ℤ \ ℝ} ∑_n f(n + x) = ∫_ℝ f` (`integral_tsum_int`). Integration over `2ℤ \ ℝ` may be done in
  stages, over `2ℤ \ ℤ` and then over `ℤ \ ℝ` (`integral_stages_int`).
* *Discrete groups* (`Subgroup.quotientMeasure_count_count_singleton`). For a countable group and a
  subgroup, both with counting measure, every right coset has mass `1`. In the symmetric group `S₃`
  on the points `{0, 1, 2}` with the subgroup `H = {1, (0 1)}` there are three right cosets
  (`card_rightCosets_perm`), so the formula reads `6 = 3 · 2 · 1` for `f = 1`; with the Haar
  probability measure `count / 2` on `H` each coset has mass `2`
  (`quotientMeasure_inv_two_smul_count_singleton`). The right coset `H (0 2)` is not the left coset
  `(0 2) H` (`rightCoset_ne_leftCoset`), and inversion carries the first to the second
  (`inv_rightCoset_perm`).
* *A pair with no invariant measure* (`eq_zero_of_invariant_dilations`). In the group of maps
  `x ↦ a x + b` with `a > 0`, let `H` be the subgroup `b = 0`. The modular character of the group
  is `(a, b) ↦ a`, while `H` is commutative, so its own is trivial. Hence `H \ G` has no nonzero
  right invariant measure that is finite on compact sets.
-/

public section

open MeasureTheory Measure MulAction Set

open scoped ENNReal NNReal Pointwise

namespace TauCeti.QuotientMeasureChecks

/-! ### `ℤ \ ℝ` -/

section Int

/-- The integers as an additive subgroup of the real line. -/
abbrev int : AddSubgroup ℝ := AddSubgroup.zmultiples 1

/-- The mass of a set of cosets of `ℤ` in `ℝ` is the Lebesgue measure of the part of `(0, 1]` over
it. -/
theorem addQuotientMeasure_int_apply {U : Set (AddAction.orbitRel.Quotient int ℝ)}
    (hU : MeasurableSet U) :
    (count : Measure int).addQuotientMeasure volume U =
      volume (Quotient.mk _ ⁻¹' U ∩ Ioc (0 : ℝ) 1) := by
  have h := isAddFundamentalDomain_Ioc one_pos (0 : ℝ) volume
  rw [zero_add] at h
  exact h.addProjection_respects_measure_apply _ hU

/-- With counting measure on `ℤ`, the total mass of `ℤ \ ℝ` is `1`. -/
theorem addQuotientMeasure_int_univ :
    (count : Measure int).addQuotientMeasure (volume : Measure ℝ) univ = 1 := by
  rw [addQuotientMeasure_int_apply .univ, preimage_univ, univ_inter, Real.volume_Ioc]
  simp

/-- With twice counting measure on `ℤ`, the total mass of `ℤ \ ℝ` is `1/2`. -/
theorem addQuotientMeasure_two_smul_int_univ :
    ((2 : ℝ≥0∞) • (count : Measure int)).addQuotientMeasure (volume : Measure ℝ) univ = 1 / 2 := by
  rw [addQuotientMeasure_smul_left measurePreserving_addCutoffMeasure two_ne_zero
    ENNReal.ofNat_ne_top, smul_apply, addQuotientMeasure_int_univ, smul_eq_mul, mul_one, one_div]

/-- Weil's formula for `ℤ ≤ ℝ`: summing over the translates by `ℤ` and integrating over `ℤ \ ℝ`
gives the integral over `ℝ`. -/
theorem integral_tsum_int {f : ℝ → ℝ} (hf : Integrable f) :
    ∫ q, ∑' n : int, f (n + q.out) ∂(count : Measure int).addQuotientMeasure volume =
      ∫ x, f x :=
  int.integral_addQuotientMeasure_count_tsum volume hf

/-- The even integers as an additive subgroup of the real line. -/
abbrev evenInt : AddSubgroup ℝ := AddSubgroup.zmultiples 2

/-- Even integers are integers. -/
theorem evenInt_le_int : evenInt ≤ int :=
  AddSubgroup.zmultiples_le_of_mem (AddSubgroup.mem_zmultiples_iff.2 ⟨2, by simp⟩)

/-- Integration over `2ℤ \ ℝ` in stages, over `2ℤ \ ℤ` and then over `ℤ \ ℝ`, with counting measures
on the subgroups. -/
theorem integral_stages_int {F : AddAction.orbitRel.Quotient evenInt ℝ → ℝ}
    (hF : Integrable F ((count : Measure evenInt).addQuotientMeasure volume)) :
    ∫ q, F q ∂(count : Measure evenInt).addQuotientMeasure volume =
      ∫ q, ∫ p, F (Quotient.mk _ (p.out + q.out))
        ∂(count : Measure (evenInt.addSubgroupOf int)).addQuotientMeasure (count : Measure int)
        ∂(count : Measure int).addQuotientMeasure volume := by
  have : HasAddOrbitCutoff (AddSubgroup.measureAddSubgroupOf evenInt_le_int count) int := by
    rw [AddSubgroup.measureAddSubgroupOf_count]
    infer_instance
  simpa only [AddSubgroup.measureAddSubgroupOf_count] using
    integral_addQuotientMeasure_stages evenInt_le_int measurePreserving_addCutoffMeasure
      measurePreserving_addCutoffMeasure hF

end Int

/-! ### Discrete groups -/

section Discrete

variable {G : Type*} [Group G] [Countable G] [MeasurableSpace G] [MeasurableSingletonClass G]
  (H : Subgroup G)

/-- In a countable group with counting measure, every right coset of a subgroup `H` with the measure
`count / 2` has mass `2`. For `H` of order `2`, `count / 2` is the Haar probability measure. -/
theorem quotientMeasure_inv_two_smul_count_singleton (q : orbitRel.Quotient H G) :
    ((2 : ℝ≥0∞)⁻¹ • (count : Measure H)).quotientMeasure (count : Measure G) {q} = 2 := by
  have : MeasurableSMul₂ H G := measurableSMul₂_of_countable
  rw [quotientMeasure_smul_left measurePreserving_cutoffMeasure (by simp) (by simp), inv_inv,
    smul_apply, H.quotientMeasure_count_count_singleton, smul_eq_mul, mul_one]

/-- The subgroup `{1, (0 1)}` of `S₃`, for the symmetric group on `{0, 1, 2}`. -/
abbrev swapSubgroup : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (Equiv.swap 0 1)

/-- `S₃` has three right cosets of `{1, (0 1)}`. -/
theorem card_rightCosets_perm :
    Nat.card (orbitRel.Quotient swapSubgroup (Equiv.Perm (Fin 3))) = 3 := by
  have h_index : Nat.card (orbitRel.Quotient swapSubgroup (Equiv.Perm (Fin 3))) =
      swapSubgroup.index := by
    rw [Subgroup.index_eq_card]
    -- `QuotientGroup.rightRel H` is `orbitRel H G` by definition, so the domain of the equivalence
    -- is `orbitRel.Quotient H G`.
    exact Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel swapSubgroup)
  have h_card := swapSubgroup.card_mul_index
  rw [Nat.card_zpowers, orderOf_eq_prime (p := 2) (by decide) (by decide), Nat.card_perm,
    Nat.card_fin] at h_card
  rw [h_index]
  simp only [Nat.factorial] at h_card
  lia

/-- In `S₃`, the right coset `H (0 2)` of `H = {1, (0 1)}` is not the left coset `(0 2) H`. -/
theorem rightCoset_ne_leftCoset :
    MulOpposite.op (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) •
        (swapSubgroup : Set (Equiv.Perm (Fin 3))) ≠
      (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) • (swapSubgroup : Set (Equiv.Perm (Fin 3))) := by
  intro h
  have h_mem : (Equiv.swap 0 1 * Equiv.swap 0 2 : Equiv.Perm (Fin 3)) ∈
      MulOpposite.op (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) •
        (swapSubgroup : Set (Equiv.Perm (Fin 3))) :=
    ⟨Equiv.swap 0 1, Subgroup.mem_zpowers _, rfl⟩
  rw [h, mem_smul_set_iff_inv_smul_mem, SetLike.mem_coe] at h_mem
  -- Every element of `H` fixes `2`, but `(0 2)⁻¹ (0 1) (0 2)` sends `2` to `1`.
  have h_le : swapSubgroup ≤ MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3) :=
    Subgroup.zpowers_le.2 (MulAction.mem_stabilizer_iff.2 (by decide))
  exact absurd (MulAction.mem_stabilizer_iff.1 (h_le h_mem)) (by decide)

/-- Inversion carries the right coset `H (0 2)` to the left coset `(0 2) H`. -/
theorem inv_rightCoset_perm :
    QuotientGroup.quotientRightRelEquivQuotientLeftRel swapSubgroup
      (Quotient.mk _ (Equiv.swap 0 2)) = (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) := by
  rw [QuotientGroup.quotientRightRelEquivQuotientLeftRel_mk, Equiv.swap_inv]

end Discrete

/-! ### A pair with no invariant measure -/

section AxB

/-- The dilations `x ↦ a x` in the group of maps `x ↦ a x + b` with `a > 0`. -/
def dilations : Subgroup AxB where
  carrier := {g | g.b = 0}
  one_mem' := AxB.one_b
  mul_mem' {g h} (hg : g.b = 0) (hh : h.b = 0) := by simp [hg, hh]
  inv_mem' {g} (hg : g.b = 0) := by simp [hg]

theorem mem_dilations {g : AxB} : g ∈ dilations ↔ g.b = 0 :=
  Iff.rfl

/-- There is no nonzero invariant Radon measure on `H \ G` for `G` the group of maps `x ↦ a x + b`
with `a > 0` and `H` its subgroup of dilations. -/
theorem eq_zero_of_invariant_dilations (ρ : Measure (orbitRel.Quotient dilations AxB))
    [IsFiniteMeasureOnCompacts ρ]
    [SMulInvariantMeasure AxBᵐᵒᵖ (orbitRel.Quotient dilations AxB) ρ] : ρ = 0 := by
  by_contra h_ne
  have : NeZero ρ := ⟨h_ne⟩
  have h_closed : IsClosed (dilations : Set AxB) := by
    rw [show (dilations : Set AxB) = {g | g.b = 0} from Set.ext fun _ ↦ mem_dilations]
    exact isClosed_eq AxB.continuous_b continuous_const
  have : LocallyCompactSpace dilations := h_closed.locallyCompactSpace
  -- The dilation by `2` has modular character `2` in `G`, and `1` in the commutative group `H`.
  let g : dilations := ⟨AxB.mk 2 0 two_pos, mem_dilations.2 (AxB.b_mk 2 0 two_pos)⟩
  have h_comm : g ∈ Subgroup.center dilations := Subgroup.mem_center_iff.2 fun h ↦
    Subtype.ext <| AxB.ext (by simp [mul_comm])
      (by simp [mem_dilations.1 h.property, mem_dilations.1 g.property])
  have h_eq := dilations.modularCharacter_coe_eq_of_smulInvariantMeasure (ρ := ρ) g
  rw [modularCharacter_eq_one_of_mem_center h_comm] at h_eq
  have h_two := AxB.coe_modularCharacter (g : AxB)
  rw [h_eq] at h_two
  norm_num [g] at h_two

end AxB

end TauCeti.QuotientMeasureChecks
