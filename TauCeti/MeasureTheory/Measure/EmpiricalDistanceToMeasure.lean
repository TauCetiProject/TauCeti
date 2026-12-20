/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.DistanceToMeasure
public import TauCeti.Topology.MetricSpace.KNNDist

/-!
# The distance to an empirical measure

Let `X 0, …, X (n - 1)` be a sample of points of a pseudometric space and `x` a point, and let
`TauCeti.kNNDist X x i` be the `i`-th smallest distance from `x` to the sample, counted from `i = 0`
(`TauCeti.Topology.MetricSpace.KNNDist`).

The mass radius of the sum of the Dirac masses of the sample is the `i`-th nearest-neighbour
distance at every level in `(i, i + 1]`. So, for `k ≤ n`, the square of the distance to the
empirical measure `n⁻¹ ∑ j, δ_{X j}` at mass `k / n` is the mean of the `k` smallest squared
distances from `x` to the sample. Coinciding sample points and equal distances need no special
treatment, since the balls in the definition of the mass radius are closed.

## Main results

* `MeasureTheory.Measure.massRadius_sum_dirac`: the mass radius of a sum of Dirac masses.
* `MeasureTheory.Measure.dtm_sum_dirac_sq`, `MeasureTheory.Measure.dtm_empirical_sq`: the squared
  distance to a sum of Dirac masses at mass `k`, and to the empirical measure at mass `k / n`, is
  the mean of the `k` smallest squared distances.

## References

* S. Y. Oudot, *Persistence Theory: From Quiver Representations to Data Analysis*, AMS 2015,
  Chapter 5, §6, equation (5.13), p. 110.
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

open TauCeti

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] {n : ℕ}

/-- The mass radius at `x` of the sum of the Dirac masses of a sample of size `n`, at a level in
`(i, i + 1]` with `i < n`, is the `i`-th smallest distance from `x` to the sample, counted from
`i = 0`. -/
theorem massRadius_sum_dirac (X : Fin n → E) (x : E) {i : ℕ} (hi : i < n) {u : ℝ≥0∞}
    (hiu : i < u) (hui : u ≤ i + 1) :
    massRadius (∑ j, dirac (X j)) x u = ENNReal.ofReal (kNNDist X x i) := by
  have hball (r : ℝ≥0) : (∑ j, dirac (X j)) (closedBall x r) =
      (Finset.univ.filter fun j ↦ dist x (X j) ≤ r).card := by
    classical simp [dirac_apply' _ measurableSet_closedBall, Set.indicator_apply, dist_comm]
  refine eq_of_forall_ge_iff fun c ↦ ?_
  induction c with
  | top => simp
  | coe r =>
    rw [massRadius_le_iff, hball, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_le_ofReal_iff r.coe_nonneg, kNNDist_le_iff hi]
    refine ⟨fun h ↦ by exact_mod_cast hiu.trans_le h, fun h ↦ hui.trans ?_⟩
    exact_mod_cast Nat.succ_le_of_lt h

/-- The square of the mass radius of the sum of the Dirac masses of a sample of size `n ≥ k`
integrates over the levels `u ∈ (0, k]` to the sum of the `k` smallest squared distances. -/
private theorem lintegral_massRadius_sum_dirac_sq (X : Fin n → E) (x : E) {k : ℕ} (hkn : k ≤ n) :
    ∫⁻ u in Ioc (0 : ℝ) k, massRadius (∑ j, dirac (X j)) x (ENNReal.ofReal u) ^ 2 =
      ENNReal.ofReal (∑ i ∈ Finset.range k, kNNDist X x i ^ 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : (k : ℝ) ≤ (k + 1 : ℕ) := by simp
    have hpiece : ∫⁻ u in Ioc (k : ℝ) (k + 1 : ℕ),
        massRadius (∑ j, dirac (X j)) x (ENNReal.ofReal u) ^ 2 =
          ENNReal.ofReal (kNNDist X x k ^ 2) := by
      rw [setLIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ ENNReal.ofReal (kNNDist X x k ^ 2))
        fun u hu ↦ ?_]
      · simp
      · have hku : (k : ℝ≥0∞) < ENNReal.ofReal u := by
          simpa using (ENNReal.ofReal_lt_ofReal_iff (k.cast_nonneg.trans_lt hu.1)).2 hu.1
        have huk : ENNReal.ofReal u ≤ k + 1 := by
          exact_mod_cast (ENNReal.ofReal_le_ofReal hu.2).trans_eq (ENNReal.ofReal_natCast _)
        rw [massRadius_sum_dirac X x hkn hku huk, ENNReal.ofReal_pow (kNNDist_nonneg _ _ _)]
    rw [← Ioc_union_Ioc_eq_Ioc k.cast_nonneg hk, lintegral_union measurableSet_Ioc
      (Ioc_disjoint_Ioc_of_le le_rfl), ih (Nat.le_of_succ_le hkn), hpiece,
      ← ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _),
      Finset.sum_range_succ]

/-- The square of the distance to the sum of the Dirac masses of a sample of size `n`, at mass
`k ≤ n`, is the mean of the `k` smallest squared distances from `x` to the sample. For `k = 0` both
sides are `0`. -/
theorem dtm_sum_dirac_sq (X : Fin n → E) (x : E) {k : ℕ} (hkn : k ≤ n) :
    dtm (∑ j, dirac (X j)) k x ^ 2 =
      ENNReal.ofReal (1 / k * ∑ i ∈ Finset.range k, kNNDist X x i ^ 2) := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simp
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  rw [dtm_def, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    lintegral_massRadius_sum_dirac_sq X x hkn, one_div (k : ℝ),
    ENNReal.ofReal_mul (inv_nonneg.2 hk'.le), ENNReal.ofReal_inv_of_pos hk']
  norm_num

/-- **The empirical distance to a measure.** The square of the distance to the empirical measure
`n⁻¹ ∑ j, δ_{X j}` of a sample of size `n`, at mass `k / n` with `k ≤ n`, is the mean of the `k`
smallest squared distances from `x` to the sample. For `k = 0` both sides are `0`. -/
theorem dtm_empirical_sq (X : Fin n → E) (x : E) {k : ℕ} (hkn : k ≤ n) :
    dtm ((n : ℝ≥0∞)⁻¹ • ∑ j, dirac (X j)) (k / n) x ^ 2 =
      ENNReal.ofReal (1 / k * ∑ i ∈ Finset.range k, kNNDist X x i ^ 2) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [Nat.le_zero.1 hkn]
  rw [dtm_smul (by simp) (by simpa using hn.ne'), ← dtm_sum_dirac_sq X x hkn]
  congr 2
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  simp [this]

end MeasureTheory.Measure
