/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Likelihood.Experiment
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.SpecialFunctions.Integrals.Rational

/-!
# Fisher information of a linear trend on growing windows

A Poisson process on the half-line with intensity `ϑ x + a`, `ϑ > 0` and `a ≥ 0`, is observed on
the window `[0, T]`. Its Fisher information at `ϑ` is
`∫_0^T x² / (ϑ x + a) dx = T² / (2 ϑ) - a T / ϑ² + a² / ϑ³ * log (1 + ϑ T / a)`,
which grows like `T² / (2 ϑ)`. So the information per unit length of the window is unbounded, and
the normalization by the length, which is right for repeated observation on a fixed window, fails.

## Main results

* `TauCeti.poissonFisherInformation_linearTrend_apply`: the closed form of the information.
* `TauCeti.tendsto_poissonFisherInformation_linearTrend_atTop`: the information divided by `T ^ 2`
  tends to `1 / (2 ϑ)` as the real number `T` tends to infinity.
* `TauCeti.tendsto_poissonFisherInformation_linearTrend`: the same along the windows `[0, n]`.

## References

* Yu. A. Kutoyants, *Statistical Inference for Spatial Poisson Processes*, Lecture Notes in
  Statistics 134, Springer, 1998, adaptation of Example 2.5, p. 84.
-/

public section

open MeasureTheory Filter Set
open scoped Gradient Topology

namespace TauCeti

/-- At a time `x > 0` the derivative in `ϑ` of the linear trend `ϑ x + a` is `x`. -/
private lemma gradient_linearTrend {a : ℝ} (ha : 0 ≤ a) {ϑ : EuclideanSpace ℝ (Fin 1)}
    (hϑ : 0 < ϑ 0) {x : ℝ} (hx : 0 < x) :
    ∇ (fun θ : EuclideanSpace ℝ (Fin 1) ↦ ((θ 0 * x + a).toNNReal : ℝ)) ϑ 0 = x := by
  have hev : (fun θ : EuclideanSpace ℝ (Fin 1) ↦ ((θ 0 * x + a).toNNReal : ℝ)) =ᶠ[𝓝 ϑ]
      fun θ ↦ x * θ 0 + a := by
    have hc : ContinuousAt (fun θ : EuclideanSpace ℝ (Fin 1) ↦ θ 0) ϑ := by fun_prop
    filter_upwards [hc.eventually (lt_mem_nhds hϑ)] with θ hθ
    rw [Real.coe_toNNReal _ (by positivity), mul_comm]
  rw [hev.gradient_eq, gradient_add_const, gradient_const_mul, gradient_euclideanSpace_apply]
  simp

/-- **The Fisher information of a linear trend.** For the intensity `ϑ x + a` on the window
`[0, T]`, with `ϑ > 0` and `a ≥ 0`, the Fisher information is
`T² / (2 ϑ) - a T / ϑ² + a² / ϑ³ * log (1 + ϑ T / a)`. For `a = 0` it is `T² / (2 ϑ)`. -/
theorem poissonFisherInformation_linearTrend_apply {a : ℝ} (ha : 0 ≤ a)
    {ϑ : EuclideanSpace ℝ (Fin 1)} (hϑ : 0 < ϑ 0) {T : ℝ} (hT : 0 ≤ T) :
    poissonFisherInformation volume (Icc (0 : ℝ) T) (fun θ x ↦ (θ 0 * x + a).toNNReal) ϑ 0 0 =
      T ^ 2 / (2 * ϑ 0) - a * T / ϑ 0 ^ 2 + a ^ 2 / ϑ 0 ^ 3 * Real.log (1 + ϑ 0 * T / a) := by
  have hint : poissonFisherInformation volume (Icc (0 : ℝ) T) (fun θ x ↦ (θ 0 * x + a).toNNReal)
      ϑ 0 0 = ∫ x in (0)..T, x ^ 2 / (ϑ 0 * x + a) := by
    rw [poissonFisherInformation_apply_eq_integral_gradient, integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le hT]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    have hpos : 0 ≤ ϑ 0 * x + a := add_nonneg (mul_pos hϑ hx.1).le ha
    simp only [gradient_linearTrend ha hϑ hx.1, Real.coe_toNNReal _ hpos, sq]
  rw [hint]
  rcases ha.eq_or_lt with rfl | ha
  · have h (x : ℝ) : x ^ 2 / (ϑ 0 * x + 0) = x / ϑ 0 := by
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      · field_simp
        ring
    simp only [h, intervalIntegral.integral_div, integral_id]
    simp [div_div]
  · rw [integral_sq_div_mul_add hϑ.ne' fun x hx ↦ ?_]
    · have h : (ϑ 0 * T + a) / (ϑ 0 * 0 + a) = 1 + ϑ 0 * T / a := by
        field_simp
        ring
      rw [h]
      ring
    · rw [uIcc_of_le hT] at hx
      exact (add_pos_of_nonneg_of_pos (mul_nonneg hϑ.le hx.1) ha).ne'

/-- **Growth of the Fisher information of a linear trend.** For the intensity `ϑ x + a` with
`ϑ > 0` and `a ≥ 0`, observed on `[0, T]`, the Fisher information grows like `T² / (2 ϑ)` as the
real number `T` tends to infinity. -/
theorem tendsto_poissonFisherInformation_linearTrend_atTop {a : ℝ} (ha : 0 ≤ a)
    {ϑ : EuclideanSpace ℝ (Fin 1)} (hϑ : 0 < ϑ 0) :
    Tendsto (fun T : ℝ ↦ poissonFisherInformation volume (Icc (0 : ℝ) T)
      (fun θ x ↦ (θ 0 * x + a).toNNReal) ϑ 0 0 / T ^ 2) atTop (𝓝 (1 / (2 * ϑ 0))) := by
  have hinv : Tendsto (fun T : ℝ ↦ T⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  -- The logarithm is bounded by its argument, so its contribution is of order `1 / T`.
  have hlog : Tendsto (fun T : ℝ ↦ Real.log (1 + ϑ 0 * T / a) * T⁻¹ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun T ↦ ϑ 0 / a * T⁻¹) ?_ ?_
      (by simpa using hinv.const_mul (ϑ 0 / a))
    · filter_upwards [eventually_ge_atTop 0] with T hT
      exact mul_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity))) (by positivity)
    · filter_upwards [eventually_gt_atTop 0] with T hT
      have h : Real.log (1 + ϑ 0 * T / a) ≤ ϑ 0 * T / a := by
        have := Real.log_le_sub_one_of_pos (x := 1 + ϑ 0 * T / a) (by positivity)
        linarith
      calc Real.log (1 + ϑ 0 * T / a) * T⁻¹ ^ 2 ≤ ϑ 0 * T / a * T⁻¹ ^ 2 := by gcongr
        _ = ϑ 0 / a * T⁻¹ := by field_simp
  have hlim := ((tendsto_const_nhds (x := 1 / (2 * ϑ 0))).sub
    (hinv.const_mul (a / ϑ 0 ^ 2))).add (hlog.const_mul (a ^ 2 / ϑ 0 ^ 3))
  simp only [mul_zero, sub_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  rw [poissonFisherInformation_linearTrend_apply ha hϑ hT.le]
  field_simp

/-- The Fisher information of the linear trend `ϑ x + a`, with `ϑ > 0` and `a ≥ 0`, on the windows
`[0, n]` grows like `n² / (2 ϑ)`. -/
theorem tendsto_poissonFisherInformation_linearTrend {a : ℝ} (ha : 0 ≤ a)
    {ϑ : EuclideanSpace ℝ (Fin 1)} (hϑ : 0 < ϑ 0) :
    Tendsto (fun n : ℕ ↦ poissonFisherInformation volume (Icc (0 : ℝ) n)
      (fun θ x ↦ (θ 0 * x + a).toNNReal) ϑ 0 0 / (n : ℝ) ^ 2) atTop (𝓝 (1 / (2 * ϑ 0))) :=
  (tendsto_poissonFisherInformation_linearTrend_atTop ha hϑ).comp tendsto_natCast_atTop_atTop

end TauCeti
