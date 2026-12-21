/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.MaximalFunction

/-!
# Lintegral corollaries of the Hardy–Littlewood maximal function

This file records two general lintegral bounds derived from the centred Hardy–Littlewood maximal
function `TauCeti.maximalFunction`:

* `TauCeti.lintegral_rpow_ball_le_measure_mul_maximalFunction`: the `Lˢ` norm of `f` on a ball
  `B(x, r)` of finite measure is at most `μ(B(x, r)) ^ s⁻¹ * M(‖f‖ₑ ^ s)(x) ^ s⁻¹`.
* `TauCeti.lintegral_maximalFunction_rpow_rpow_inv_le`: for `0 < q < r`, the `Lʳ` lintegral of
  `(M(‖f‖ₑ ^ q)) ^ q⁻¹` is bounded by `maximalFunctionConst n (r / q) ^ r⁻¹ * ‖f‖_{Lʳ}`.
-/

public section

namespace TauCeti

open _root_.MeasureTheory Metric Module
open scoped ENNReal

/-- The `Lˢ` norm of `f` on a ball of finite measure is at most `μ(ball x r)^(1/s)` times the
`s`-th root of the maximal function of `‖f‖ₑ^s` at its centre. -/
theorem lintegral_rpow_ball_le_measure_mul_maximalFunction {X F : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [ENorm F] {μ : Measure X} {f : X → F} {x : X} {r s : ℝ}
    (hs : 0 ≤ s) (hμ : μ (ball x r) ≠ ∞) :
    (∫⁻ y in ball x r, ‖f y‖ₑ ^ s ∂μ) ^ s⁻¹ ≤
      μ (ball x r) ^ s⁻¹ * maximalFunction μ (fun y => ‖f y‖ₑ ^ s) x ^ s⁻¹ := by
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hs)]
  gcongr
  simpa only [eNorm_eq_self] using
    setLIntegral_ball_le_measure_mul_maximalFunction (f := fun y => ‖f y‖ₑ ^ s)
      (μ := μ) (x := x) (r := r) hμ

/-- **The `Lʳ` lintegral form of the maximal inequality for `M_q f = (M (‖f‖ₑ ^ q)) ^ (1 / q)`.**
For `0 < q < r`, the `Lʳ` lintegral of `(M (‖f‖ₑ ^ q)) ^ (1 / q)` is bounded by
`maximalFunctionConst n (r / q) ^ r⁻¹ * eLpNorm f (ENNReal.ofReal r) μ`. -/
theorem lintegral_maximalFunction_rpow_rpow_inv_le {E F : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace F] [ContinuousENorm F] (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → F} (hf : AEMeasurable (fun x => ‖f x‖ₑ) μ) {q r : ℝ} (hq : 0 < q) (hqr : q < r) :
    (∫⁻ x, (maximalFunction μ (fun y => ‖f y‖ₑ ^ q) x ^ q⁻¹) ^ r ∂μ) ^ r⁻¹ ≤
      maximalFunctionConst (finrank ℝ E) (r / q) ^ r⁻¹ * eLpNorm f (ENNReal.ofReal r) μ := by
  have hr : 0 < r := hq.trans hqr
  have h := eLpNorm_maximalFunction_rpow_rpow_inv_le μ hf (p := ENNReal.ofReal r) hq
    (by simpa [ENNReal.toReal_ofReal hr.le] using hqr)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hr).ne' ENNReal.ofReal_ne_top
    ((measurable_maximalFunction μ _).pow_const _).aestronglyMeasurable,
    ENNReal.toReal_ofReal hr.le, one_div] at h
  simpa only [eNorm_eq_self] using h

end TauCeti
