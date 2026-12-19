/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticStatistics.ArithmeticFamily.Density
public import TauCeti.GroupTheory.GroupAction.Orbit.Card
public import TauCeti.GroupTheory.GroupAction.Orbit.Mass
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-!
# Stabilizer-weighted counts in arithmetic families

Given a Northcott height on an orbit space, `ArithmeticFamily.weightedOrbitCount` sums
reciprocal stabilizer orders at an inclusive height cutoff. For a finite acting group
this is the number of representatives below the cutoff divided by the order of the group.

For any acting group, the difference between the ordinary and weighted counts lies
between half and all of the number of orbits with nontrivial stabilizer. Consequently
the counts are asymptotically equivalent exactly when those exceptional orbits have
relative density zero. In applying this criterion to binary quartics one uses projective
stabilizers, since the scalar matrices `±1` already fix every integral quartic.

## References

* M. Bhargava and A. Shankar, *Binary quartic forms having bounded invariants, and the
  boundedness of the average rank of elliptic curves*, Ann. of Math. 181 (2015),
  §2.1, equation (8) and Lemma 2.4.
-/

public section

open MulAction MulAction.orbitRel.Quotient Filter Asymptotics

namespace TauCeti.ArithmeticFamily

variable {G V : Type*} [Group G] [MulAction G V]
  (F : ArithmeticFamily (orbitRel.Quotient G V)) (S : Set (orbitRel.Quotient G V))

/-- Count orbits in `S` of height at most `X`, weighting each by the reciprocal of its
stabilizer order. Infinite stabilizers contribute zero. -/
noncomputable def weightedOrbitCount (X : ℝ) : ℝ :=
  F.weightedCount (S.indicator stabilizerWeight) X

theorem weightedOrbitCount_def (X : ℝ) :
    F.weightedOrbitCount S X = F.weightedCount (S.indicator stabilizerWeight) X :=
  (rfl)

/-- The weighted count is the sum of the orbit weights on the bounded part of `S`. -/
theorem weightedOrbitCount_apply [DecidablePred (· ∈ S)] (X : ℝ) :
    F.weightedOrbitCount S X =
      ∑ q ∈ (F.heightLE X).filter (· ∈ S), q.stabilizerWeight := by
  simp [weightedOrbitCount_def, weightedCount_apply, Finset.sum_filter, Set.indicator_apply]

/-- The empty subfamily has zero mass at every cutoff. -/
@[simp] theorem weightedOrbitCount_empty (X : ℝ) : F.weightedOrbitCount ∅ X = 0 := by
  classical
  simp [weightedOrbitCount_apply]

/-- Orbit mass is nonnegative at every cutoff. -/
theorem weightedOrbitCount_nonneg (X : ℝ) : 0 ≤ F.weightedOrbitCount S X := by
  classical
  rw [weightedOrbitCount_apply]
  exact Finset.sum_nonneg fun q _ ↦ q.stabilizerWeight_nonneg

/-- Enlarging the subfamily can only increase the weighted orbit count. -/
theorem weightedOrbitCount_mono_set {S T : Set (orbitRel.Quotient G V)} (h : S ⊆ T) (X : ℝ) :
    F.weightedOrbitCount S X ≤ F.weightedOrbitCount T X := by
  classical
  rw [weightedOrbitCount_apply, weightedOrbitCount_apply]
  exact Finset.sum_mono_set_of_nonneg stabilizerWeight_nonneg
    (Finset.monotone_filter_right _ fun _ _ hq ↦ h hq)

/-- The weighted orbit count is monotone in the height cutoff. -/
theorem weightedOrbitCount_mono : Monotone (F.weightedOrbitCount S) := by
  classical
  intro X Y h
  rw [weightedOrbitCount_apply, weightedOrbitCount_apply]
  exact Finset.sum_mono_set_of_nonneg stabilizerWeight_nonneg
    (Finset.filter_subset_filter _ (F.heightLE_mono h))

/-- For a finite acting group, counting representatives with the pulled-back height
multiplies the mass by the order of the group. The space of representatives may be infinite. -/
theorem count_comap_orbitRel_mk [Finite G] (X : ℝ) :
    ((F.comap (Quotient.mk (orbitRel G V))).count (Quotient.mk (orbitRel G V) ⁻¹' S) X : ℝ) =
      Nat.card G * F.weightedOrbitCount S X := by
  classical
  rw [count_comap, weightedOrbitCount_def, weightedCount_apply, weightedCount_apply,
    Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hq : q ∈ S
  · rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq,
      natCard_mul_stabilizerWeight_eq_natCard_orbit]
    exact congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦
      orbitRel.Quotient.mem_orbit.symm))
  · simp only [Set.indicator_of_notMem hq, Nat.cast_zero, mul_zero]

/-- Only exceptional orbits contribute to the discrepancy between the counts, with
contribution `1 - 1/r` at a finite stabilizer of order `r > 1` and `1` at an infinite one. -/
theorem count_sub_weightedOrbitCount_eq_sum [DecidablePred (· ∈ S)] (X : ℝ) :
    F.count S X - F.weightedOrbitCount S X =
      ∑ q ∈ (F.heightLE X).filter (fun q ↦ cardStabilizerOnOrbit q ≠ 1 ∧ q ∈ S),
        (1 - q.stabilizerWeight) := by
  classical
  rw [weightedOrbitCount_apply, count_eq_weightedCount_indicator, weightedCount_apply,
    Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases h : cardStabilizerOnOrbit q = 1
  · simp [Set.indicator_apply, h, q.stabilizerWeight_eq_one_iff.mpr h]
  · by_cases hq : q ∈ S <;> simp [h, hq]

/-- Each exceptional orbit accounts for at most one unit of the discrepancy. -/
theorem count_sub_weightedOrbitCount_le (X : ℝ) :
    F.count S X - F.weightedOrbitCount S X ≤
      F.count ({q | cardStabilizerOnOrbit q ≠ 1} ∩ S) X := by
  classical
  rw [count_sub_weightedOrbitCount_eq_sum, count_eq_weightedCount_indicator,
    weightedCount_apply, Finset.sum_filter]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  simp only [Set.indicator_apply, Set.mem_inter_iff, Set.mem_ofPred_eq]
  split
  · exact sub_le_self _ q.stabilizerWeight_nonneg
  · exact le_rfl

/-- Each exceptional orbit accounts for at least half a unit of the discrepancy. -/
theorem half_count_le_count_sub_weightedOrbitCount (X : ℝ) :
    (F.count ({q | cardStabilizerOnOrbit q ≠ 1} ∩ S) X : ℝ) / 2 ≤
      F.count S X - F.weightedOrbitCount S X := by
  classical
  rw [count_sub_weightedOrbitCount_eq_sum, count_eq_weightedCount_indicator,
    weightedCount_apply, Finset.sum_div, Finset.sum_filter]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  by_cases hq : cardStabilizerOnOrbit q ≠ 1 ∧ q ∈ S
  · simp only [Set.indicator_apply, Set.mem_inter_iff, Set.mem_ofPred_eq, ite_eq_left hq]
    linarith [stabilizerWeight_le_half hq.1]
  · simp [hq]

/-- The weighted orbit count never exceeds the ordinary count. -/
theorem weightedOrbitCount_le_count (X : ℝ) : F.weightedOrbitCount S X ≤ F.count S X :=
  sub_nonneg.mp (le_trans (by positivity) (F.half_count_le_count_sub_weightedOrbitCount S X))

/-- The counts coincide exactly when every stabilizer in the bounded subfamily is trivial. -/
theorem weightedOrbitCount_eq_count_iff (X : ℝ) :
    F.weightedOrbitCount S X = F.count S X ↔
      ∀ q ∈ S, F.height q ≤ X → cardStabilizerOnOrbit q = 1 := by
  classical
  rw [eq_comm, ← sub_eq_zero, count_sub_weightedOrbitCount_eq_sum,
    Finset.sum_eq_zero_iff_of_nonneg (fun q _ ↦ sub_nonneg.mpr q.stabilizerWeight_le_one)]
  simp only [Finset.mem_filter, mem_heightLE, sub_eq_zero, eq_comm (a := (1 : ℝ)),
    stabilizerWeight_eq_one_iff]
  grind

/-- The error in replacing mass by ordinary count has the same order as the exceptional
count. In particular any big-O bound on the latter transfers to the error. -/
theorem weightedOrbitCount_sub_count_isTheta (l : Filter ℝ) :
    (F.weightedOrbitCount S - fun X ↦ (F.count S X : ℝ)) =Θ[l]
      fun X ↦ (F.count ({q | cardStabilizerOnOrbit q ≠ 1} ∩ S) X : ℝ) := by
  have hnorm (X : ℝ) :
      ‖F.weightedOrbitCount S X - F.count S X‖ = F.count S X - F.weightedOrbitCount S X := by
    rw [Real.norm_eq_abs, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (F.weightedOrbitCount_le_count S X))]
  constructor
  · refine isBigO_of_le l fun X ↦ ?_
    rw [Pi.sub_apply, hnorm, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact F.count_sub_weightedOrbitCount_le S X
  · refine isBigO_of_le' (c := 2) l fun X ↦ ?_
    rw [Pi.sub_apply, hnorm, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    linarith [F.half_count_le_count_sub_weightedOrbitCount S X]

/-- The weighted and unweighted orbit counts are asymptotically equivalent exactly
when the orbits with nontrivial stabilizer have relative density zero in `S`.
This includes the empty subfamily, for which both counts vanish identically. -/
theorem weightedOrbitCount_isEquivalent_count_iff :
    F.weightedOrbitCount S ~[atTop] (fun X ↦ (F.count S X : ℝ)) ↔
      F.HasDensity {q | cardStabilizerOnOrbit q ≠ 1} S 0 := by
  rw [IsEquivalent, (F.weightedOrbitCount_sub_count_isTheta S atTop).isLittleO_congr_left,
    hasDensity_iff_tendsto_ratio, isLittleO_iff_tendsto]
  · simp only [funext (F.ratio_apply _ _)]
  · intro X hX
    rw [← F.ratio_mul_count, hX, mul_zero]

end TauCeti.ArithmeticFamily
