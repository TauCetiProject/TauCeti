/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.AxB
public import TauCeti.MeasureTheory.Group.QuotientMeasure.Discrete
public import TauCeti.MeasureTheory.Group.TypeTags
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.GroupTheory.Coset.Basic

/-!
# Checks for Weil's quotient measures

Worked examples for `TauCeti/MeasureTheory/Group/QuotientMeasure/Subgroup.lean`.

* *`ℤ \ ℝ`* (`quotientMeasure_int_univ`, `quotientMeasure_two_smul_int_univ`). With Lebesgue
  measure on `ℝ` and counting measure on `ℤ`, the quotient measure has total mass `1`; with twice
  counting measure on `ℤ` it has total mass `1/2`. The measure of a set of cosets is the Lebesgue
  measure of its part over `(0, 1]` (`quotientMeasure_int_apply`), and Weil's formula reads
  `∫_{ℤ \ ℝ} ∑_n f(n + x) = ∫_ℝ f` (`integral_tsum_int`). The groups are written multiplicatively,
  as `Multiplicative ℝ`.
* *Discrete groups* (`quotientMeasure_count_count`). For a countable discrete group and a subgroup,
  both with counting measure, every right coset has mass `1`. In the symmetric group `S₃` with the
  subgroup `H = {1, (1 2)}` there are three right cosets (`card_rightCosets_perm`), so the formula
  reads `6 = 3 · 2 · 1` for `f = 1`; with the Haar probability measure `count / 2` on `H` each coset
  has mass `2` (`quotientMeasure_half_count`). The right coset `H (1 3)` is not the left coset
  `(1 3) H` (`rightCoset_ne_leftCoset`), and inversion carries the first to the second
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

/-- The integers in the real line, written multiplicatively. -/
abbrev int : Subgroup (Multiplicative ℝ) := AddSubgroup.toSubgroup (AddSubgroup.zmultiples (1 : ℝ))

/-- Lebesgue measure on the real line, written multiplicatively. -/
noncomputable abbrev lebesgue : Measure (Multiplicative ℝ) := (volume : Measure ℝ)

/-- The Lebesgue measure of a set of real numbers, written multiplicatively, is its volume. -/
theorem lebesgue_preimage_toAdd (s : Set ℝ) : lebesgue (Multiplicative.toAdd ⁻¹' s) = volume s :=
  -- `Multiplicative ℝ` is `ℝ` with the same σ-algebra, `toAdd` is the identity, and `lebesgue` is
  -- `volume`, all by definition.
  (rfl)

-- The elements of `AddSubgroup.toSubgroup A` are those of `A` by definition, and the topology of
-- `Multiplicative ℝ` is that of `ℝ`, so the two subspace topologies are the same.
instance discreteTopology_int : DiscreteTopology int :=
  inferInstanceAs (DiscreteTopology (AddSubgroup.zmultiples (1 : ℝ)))

-- Instance search does not see through the abbreviation `lebesgue` here, so the instance for
-- `volume` on the type tag is restated.
/-- Lebesgue measure on `Multiplicative ℝ` is a Haar measure. -/
instance isHaarMeasure_lebesgue : lebesgue.IsHaarMeasure :=
  instIsHaarMeasureMultiplicative (volume : Measure ℝ)

/-- The half-open unit interval is a fundamental domain for `ℤ` acting on `ℝ`. -/
theorem isFundamentalDomain_int :
    IsFundamentalDomain int (Multiplicative.toAdd ⁻¹' Ioc (0 : ℝ) 1) lebesgue := by
  have h := isAddFundamentalDomain_Ioc one_pos (0 : ℝ) volume
  rw [zero_add] at h
  -- `Multiplicative ℝ` is `ℝ` by definition, with the same σ-algebra, and `lebesgue` is `volume`.
  -- `int` has the elements of `AddSubgroup.zmultiples 1`, and `n • x` for `int` is `n +ᵥ x`. So the
  -- three conditions on a fundamental domain are the same for the two actions.
  exact ⟨h.nullMeasurableSet, h.ae_covers, h.aedisjoint⟩

/-- The mass of a set of cosets of `ℤ` in `ℝ` is the Lebesgue measure of the part of `(0, 1]` over
it. -/
theorem quotientMeasure_int_apply {U : Set (orbitRel.Quotient int (Multiplicative ℝ))}
    (hU : MeasurableSet U) :
    (count : Measure int).quotientMeasure lebesgue U =
      lebesgue (Quotient.mk _ ⁻¹' U ∩ Multiplicative.toAdd ⁻¹' Ioc (0 : ℝ) 1) :=
  isFundamentalDomain_int.projection_respects_measure_apply _ hU

/-- With counting measure on `ℤ`, the total mass of `ℤ \ ℝ` is `1`. -/
theorem quotientMeasure_int_univ : (count : Measure int).quotientMeasure lebesgue univ = 1 := by
  rw [quotientMeasure_int_apply .univ, preimage_univ, univ_inter, lebesgue_preimage_toAdd,
    Real.volume_Ioc]
  simp

/-- With twice counting measure on `ℤ`, the total mass of `ℤ \ ℝ` is `1/2`. -/
theorem quotientMeasure_two_smul_int_univ :
    ((2 : ℝ≥0∞) • (count : Measure int)).quotientMeasure lebesgue univ = 1 / 2 := by
  have : Countable int := int.countable_of_discreteTopology
  have : IsClosed (int : Set (Multiplicative ℝ)) := int.isClosed_of_discreteTopology
  have hmod := int.modularCharacter_coe_eq_of_discreteTopology fun _ ↦ by
    rw [modularCharacter_eq_one_of_isMulRightInvariant lebesgue, one_apply]
  rw [quotientMeasure_smul_left (int.measurePreserving_smul_cutoffMeasure hmod) two_ne_zero
    ENNReal.ofNat_ne_top, smul_apply, quotientMeasure_int_univ, smul_eq_mul, mul_one, one_div]

/-- Weil's formula for `ℤ ≤ ℝ`: summing over the translates by `ℤ` and integrating over `ℤ \ ℝ`
gives the integral over `ℝ`. -/
theorem integral_tsum_int {f : Multiplicative ℝ → ℝ} (hf : Integrable f lebesgue) :
    ∫ q, ∑' n : int, f (n * q.out) ∂(count : Measure int).quotientMeasure lebesgue =
      ∫ x, f x ∂lebesgue :=
  int.integral_quotientMeasure_count_tsum lebesgue hf

end Int

/-! ### Discrete groups -/

section Discrete

variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Countable G]
  [MeasurableSpace G] [BorelSpace G] (H : Subgroup G)

/-- The hypothesis of the results on quotient measures holds in a countable discrete group. -/
private theorem measurePreserving_smul_count :
    MeasurePreserving (fun p : G × H ↦ p.2 • p.1)
      (((count : Measure H).cutoffMeasure count).prod count) (count : Measure G) :=
  have : IsClosed (H : Set G) := isClosed_discrete _
  H.measurePreserving_smul_cutoffMeasure
    (H.modularCharacter_coe_eq_of_discreteTopology fun _ ↦
      TauCeti.modularCharacter_eq_one_of_discreteTopology _)

/-- In a countable discrete group with counting measure, every right coset of a subgroup with
counting measure has mass `1`. -/
theorem quotientMeasure_count_count (q : orbitRel.Quotient H G) :
    (count : Measure H).quotientMeasure (count : Measure G) {q} = 1 := by
  classical
  have hq : MeasurableSet {q} := measurableSet_quotient.2 (.of_discrete)
  -- Apply Weil's formula to the indicator of a representative of `q`.
  have h_sum (q' : orbitRel.Quotient H G) :
      ∫⁻ h : H, ({q.out} : Set G).indicator 1 (h • q'.out) ∂count =
        ({q} : Set (orbitRel.Quotient H G)).indicator (1 : orbitRel.Quotient H G → ℝ≥0∞) q' := by
    have h_mk (h : H) : Quotient.mk (orbitRel H G) (h • q'.out) = q' :=
      (Quotient.sound (mem_orbit q'.out h)).trans q'.out_eq
    rw [lintegral_count]
    by_cases hq' : q' = q
    · subst hq'
      rw [tsum_eq_single 1 fun h hh ↦ indicator_of_notMem (fun h_eq ↦ hh ?_) _]
      · simp
      · simpa [Subgroup.smul_def] using h_eq
    · rw [indicator_of_notMem (by simpa using hq')]
      refine tsum_eq_zero_iff.2 fun h ↦ indicator_of_notMem (fun h_eq ↦ hq' ?_) _
      rw [← h_mk h, mem_singleton_iff.1 h_eq]
      exact q.out_eq
  have h := lintegral_quotientMeasure_lintegral (measurePreserving_smul_count H)
    (f := ({q.out} : Set G).indicator 1) (measurable_of_countable _)
  simpa only [h_sum, lintegral_indicator_one hq,
    lintegral_indicator_one (measurableSet_singleton q.out), count_singleton] using h

/-- In a countable discrete group with counting measure, every right coset of a subgroup `H` with
the measure `count / 2` has mass `2`. For `H` of order `2`, `count / 2` is the Haar probability
measure. -/
theorem quotientMeasure_half_count (q : orbitRel.Quotient H G) :
    ((2 : ℝ≥0∞)⁻¹ • (count : Measure H)).quotientMeasure (count : Measure G) {q} = 2 := by
  have : IsClosed (H : Set G) := isClosed_discrete _
  rw [quotientMeasure_smul_left (measurePreserving_smul_count H) (by simp) (by simp), inv_inv,
    smul_apply, quotientMeasure_count_count, smul_eq_mul, mul_one]

/-- The subgroup `{1, (1 2)}` of `S₃`, for the symmetric group on `{0, 1, 2}`. -/
abbrev swapSubgroup : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (Equiv.swap 0 1)

/-- `S₃` has three right cosets of `{1, (1 2)}`. -/
theorem card_rightCosets_perm :
    Nat.card (orbitRel.Quotient swapSubgroup (Equiv.Perm (Fin 3))) = 3 := by
  have h_index : Nat.card (orbitRel.Quotient swapSubgroup (Equiv.Perm (Fin 3))) =
      swapSubgroup.index :=
    Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel swapSubgroup)
  have h_card := swapSubgroup.card_mul_index
  rw [Nat.card_zpowers, orderOf_eq_prime (p := 2) (by decide) (by decide), Nat.card_perm,
    Nat.card_fin] at h_card
  rw [h_index]
  simp only [Nat.factorial] at h_card
  lia

/-- In `S₃`, the right coset `H (1 3)` of `H = {1, (1 2)}` is not the left coset `(1 3) H`. -/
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
  -- Every element of `H` fixes `3`, but `(1 3)⁻¹ (1 2) (1 3)` sends `3` to `2`. In `Fin 3` these
  -- points are `2` and `1`.
  have h_le : swapSubgroup ≤ MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3) :=
    Subgroup.zpowers_le.2 (MulAction.mem_stabilizer_iff.2 (by decide))
  exact absurd (MulAction.mem_stabilizer_iff.1 (h_le h_mem)) (by decide)

/-- Inversion carries the right coset `H (1 3)` to the left coset `(1 3) H`. -/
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
  have h_closed : IsClosed (dilations : Set AxB) := isClosed_eq AxB.continuous_b continuous_const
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
