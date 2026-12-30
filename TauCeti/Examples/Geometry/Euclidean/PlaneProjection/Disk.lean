/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Euclidean.PlaneProjection.Disk
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Measure.Hausdorff.Capacity

/-!
# The unit disk and the projection theorems

The closed unit disk has `1`-capacity `2 / π`. It is an extremal case of the projection theorems:

* it attains equality in Mattila's lower bound for the Favard length, both sides being `2 π`;
* the equilibrium measure attains equality in Mattila's inequality, both sides being `π / 2`, while
  for the normalised area measure, of `1`-energy `16 / (3 π)`, the inequality is strict;
* its `1`-capacity is positive while each of its projections has `1`-capacity zero, so that
  Kaufman's theorem for `α`-capacities, `α < 1`, fails for `α = 1`.
-/

public section

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal Real

namespace TauCeti

/-- The `1`-capacity of the closed unit disk is `2 / π`. -/
example : capacity 1 (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) = ENNReal.ofReal (2 / π) := by
  simp

/-- The closed unit disk attains equality in Mattila's lower bound for the Favard length. -/
example : ENNReal.ofReal (π ^ 2) * capacity 1 (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) =
    ∫⁻ θ in Ico 0 π, volume (planeLineProj θ '' closedBall 0 1) := by
  rw [setLIntegral_volume_image_planeLineProj_closedBall, capacity_one_closedBall,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- The potential of the equilibrium measure of the unit disk is `π / 2` at every point of the
closed disk. -/
example {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ closedBall 0 1) :
    ∫⁻ y, edist x y ^ (-1 : ℝ) ∂diskEquilibriumMeasure 0 1 = ENNReal.ofReal (π / 2) := by
  simpa using lintegral_edist_rpow_neg_one_diskEquilibriumMeasure hx

/-- The equilibrium measure of the unit disk attains equality in Mattila's inequality. -/
example : ∫⁻ θ in Ico 0 π, (volume (planeLineProj θ '' closedBall 0 1))⁻¹ =
    energy 1 (diskEquilibriumMeasure 0 1) := by
  rw [setLIntegral_inv_volume_image_planeLineProj_closedBall 0 one_pos,
    energy_one_diskEquilibriumMeasure]

/-- The integral of the squared lengths of the parallel chords of the unit disk is `16 / 3`. -/
private theorem lintegral_ofReal_two_mul_sqrt_one_sub_sq_sq :
    ∫⁻ t : ℝ, ENNReal.ofReal (2 * √(1 - t ^ 2)) ^ 2 = ENNReal.ofReal (16 / 3) := by
  have h (t : ℝ) : ENNReal.ofReal (2 * √(1 - t ^ 2)) ^ 2 =
      (Ioc (-1 : ℝ) 1).indicator (fun t => ENNReal.ofReal (4 * (1 - t ^ 2))) t := by
    rw [← ENNReal.ofReal_pow (by positivity), mul_pow]
    by_cases ht : t ∈ Ioc (-1 : ℝ) 1
    · rw [indicator_of_mem ht, Real.sq_sqrt (by nlinarith [ht.1, ht.2])]
      norm_num
    · have : 1 - t ^ 2 ≤ 0 := by
        by_contra h
        exact ht ⟨by nlinarith, by nlinarith⟩
      simp [indicator_of_notMem ht, Real.sqrt_eq_zero_of_nonpos this]
  simp only [h]
  rw [lintegral_indicator measurableSet_Ioc, ← ofReal_integral_eq_lintegral_ofReal,
    ← intervalIntegral.integral_of_le (by norm_num)]
  · congr 1
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (by simp) (by simp)]
    norm_num
  · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
  · exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht => by
      rw [Pi.zero_apply]
      nlinarith [ht.1, ht.2]

/-- The normalised area measure of the unit disk has `1`-energy `16 / (3 π)`. -/
theorem energy_one_cond_ball :
    energy 1 (volume[|ball (0 : EuclideanSpace ℝ (Fin 2)) 1]) = ENNReal.ofReal (16 / (3 * π)) := by
  have hm : Measurable ((ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator
      (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞)) :=
    measurable_one.indicator measurableSet_ball
  have hvol : volume (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = ENNReal.ofReal π := by
    simp [EuclideanSpace.volume_ball_fin_two]
  rw [ProbabilityTheory.cond, hvol, energy_smul_measure _ _ (by simp [Real.pi_pos]),
    ← withDensity_indicator_one measurableSet_ball, hm.aemeasurable.energy_one_withDensity]
  simp only [planeRadon_indicator_ball _ zero_le_one, map_zero, sub_zero, one_pow,
    lintegral_ofReal_two_mul_sqrt_one_sub_sq_sq]
  rw [setLIntegral_const, Real.volume_Ico, sub_zero, ← ENNReal.ofReal_inv_of_pos Real.pi_pos,
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- Mattila's inequality is strict for the normalised area measure of the unit disk. -/
example : ∫⁻ θ in Ico 0 π, (volume (planeLineProj θ '' closedBall 0 1))⁻¹ <
    energy 1 (volume[|ball (0 : EuclideanSpace ℝ (Fin 2)) 1]) := by
  rw [setLIntegral_inv_volume_image_planeLineProj_closedBall 0 one_pos, energy_one_cond_ball,
    ENNReal.ofReal_lt_ofReal_iff (by positivity), div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Real.pi_lt_d2, Real.pi_pos]

/-- Kaufman's theorem for capacities fails for `α = 1`: the closed unit disk has positive
`1`-capacity, but none of its projections has. -/
example : capacity 1 (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ≠ 0 ∧
    ∀ θ, capacity 1 (planeLineProj θ '' closedBall 0 1) = 0 := by
  refine ⟨by simp [Real.pi_pos], fun θ => ?_⟩
  refine capacity_eq_zero_of_hausdorffMeasure_ne_top one_pos ?_
  rw [image_planeLineProj_closedBall, hausdorffMeasure_real]
  exact measure_closedBall_lt_top.ne

end TauCeti
