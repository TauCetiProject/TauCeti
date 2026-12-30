/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
public import TauCeti.Probability.Distributions.Arcsine.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import TauCeti.Analysis.Complex.Approximation.BernsteinWalsh
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Arcsine.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.LevelSet
import TauCeti.Probability.Distributions.Arcsine.LogPotential

/-!
# The logarithmic potential of Chebyshev's measure in the complex plane

Chebyshev's measure `Polynomial.Chebyshev.measureT` is `dx / √(1 - x²)` on `(-1, 1)`. This file
computes `∫ log ‖z - x‖ / √(1 - x²) dx` at every complex `z`, on and off the segment `[-1, 1]`.

Write `z = (ξ + ξ⁻¹) / 2` with `‖ξ‖ ≥ 1`; explicitly, `ξ = z + √(z - 1) √(z + 1)` with principal
square roots. With `x = cos θ` one has `‖z - cos θ‖ = ‖e^{iθ} - ξ‖ ‖e^{iθ} - ξ⁻¹‖ / 2`, so the
integral is a combination of two logarithmic averages over the unit circle, `log⁺ ‖ξ‖ = log ‖ξ‖` and
`log⁺ ‖ξ⁻¹‖ = 0`. On the segment, where `‖ξ‖ = 1`, the value is the constant
`-π log 2`.

## Main results

* `Polynomial.Chebyshev.integrable_log_norm_sub_measureT`: the logarithmic kernel at every complex
  point is integrable against `measureT`.
* `Polynomial.Chebyshev.integral_log_norm_sub_measureT`: its integral is
  `π (log ‖z + √(z - 1) √(z + 1)‖ - log 2)`.
* `Polynomial.Chebyshev.inv_pi_smul_map_ofReal_measureT`: the normalized measure `π⁻¹ • measureT` in
  the complex plane as an image of the arcsine law on `[0, 1]`.

## References

* S. V. Borodachov, D. P. Hardin and E. B. Saff, *Discrete Energy on Rectifiable Sets*, Springer,
  2019, proof of Proposition 4.6.1, pp. 176–177.
-/

public section

open MeasureTheory Set Real Filter
open TauCeti.Probability

namespace Polynomial.Chebyshev

/-- For every complex `z`, the function `x ↦ log ‖z - x‖` is integrable against Chebyshev's
measure. -/
theorem integrable_log_norm_sub_measureT (z : ℂ) :
    Integrable (fun x : ℝ => Real.log ‖z - x‖) measureT := by
  by_cases hz : z.im = 0
  · obtain ⟨x, rfl⟩ : ∃ x : ℝ, (x : ℂ) = z := ⟨z.re, Complex.ext rfl (by simpa using hz.symm)⟩
    have hemb : MeasurableEmbedding fun t : ℝ => 2 * t - 1 :=
      (measurableEmbedding_subRight 1).comp (measurableEmbedding_mulLeft₀ two_ne_zero)
    rw [measureT_eq_smul_map_arcsineMeasure]
    refine Integrable.smul_measure (hemb.integrable_map_iff.2 ?_) ENNReal.ofReal_ne_top
    refine ((integrable_const (Real.log 2)).add
      (integrable_log_abs_sub_arcsineMeasure ((x + 1) / 2))).congr ?_
    filter_upwards [Measure.ae_ne arcsineMeasure ((x + 1) / 2)] with t ht
    have h : x - (2 * t - 1) = 2 * ((x + 1) / 2 - t) := by ring
    rw [Pi.add_apply, Function.comp_apply, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, h, abs_mul,
      abs_two, Real.log_mul two_ne_zero (abs_ne_zero.2 (sub_ne_zero.2 ht.symm))]
  · refine integrable_measureT (ContinuousOn.log (by fun_prop) fun x _ => ?_)
    rw [norm_ne_zero_iff, sub_ne_zero]
    rintro rfl
    exact hz (Complex.ofReal_im x)

/-- `‖z - cos θ‖` at `z = (ξ + ξ⁻¹) / 2`, in terms of the distances of `exp (θ * I)` to `ξ` and
`ξ⁻¹`. -/
private theorem norm_joukowski_sub_cos {ξ : ℂ} (hξ : ξ ≠ 0) (θ : ℝ) :
    ‖(ξ + ξ⁻¹) / 2 - (Real.cos θ : ℂ)‖ = ‖circleMap 0 1 θ - ξ‖ * ‖circleMap 0 1 θ - ξ⁻¹‖ / 2 := by
  have hu : ‖circleMap 0 1 θ‖ = 1 := by simp
  have hu0 : circleMap 0 1 θ ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)
  have hcos : (Real.cos θ : ℂ) = (circleMap 0 1 θ + (circleMap 0 1 θ)⁻¹) / 2 := by
    rw [circleMap_zero, Complex.ofReal_one, one_mul, ← Complex.exp_neg, Complex.ofReal_cos,
      Complex.cos, neg_mul]
  have h : (ξ + ξ⁻¹) / 2 - (Real.cos θ : ℂ) =
      -((circleMap 0 1 θ - ξ) * (circleMap 0 1 θ - ξ⁻¹) / (2 * circleMap 0 1 θ)) := by
    rw [hcos]
    field_simp
    ring
  rw [h, norm_neg, norm_div, norm_mul, norm_mul, hu, mul_one, Complex.norm_two]

/-- **The logarithmic potential of Chebyshev's measure.** For every complex `z`,
`∫ log ‖z - x‖ / √(1 - x²) dx` over `[-1, 1]` is `π (log ‖z + √(z - 1) √(z + 1)‖ - log 2)`. -/
theorem integral_log_norm_sub_measureT (z : ℂ) :
    ∫ x : ℝ, Real.log ‖z - x‖ ∂measureT =
      π * (Real.log ‖z + Complex.sqrt (z - 1) * Complex.sqrt (z + 1)‖ - Real.log 2) := by
  set ξ := z + Complex.sqrt (z - 1) * Complex.sqrt (z + 1)
  have hz : (ξ + ξ⁻¹) / 2 = z := Complex.joukowski_add_sqrt_mul_sqrt z
  have hξ1 : 1 ≤ ‖ξ‖ := Complex.one_le_norm_add_sqrt_mul_sqrt z
  have hξ : ξ ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hξ1)
  have hint (a : ℂ) :
      IntervalIntegrable (fun θ => Real.log ‖circleMap 0 1 θ - a‖) volume 0 (2 * π) :=
    MeromorphicOn.circleIntegrable_log_norm (f := fun w => w - a) (by fun_prop)
  have havg (a : ℂ) : (2 * π)⁻¹ * ∫ θ in 0..2 * π, Real.log ‖circleMap 0 1 θ - a‖ = log⁺ ‖a‖ := by
    rw [← circleAverage_log_norm_sub_const_eq_posLog, circleAverage_def, smul_eq_mul]
  have hcongr : ∫ θ in 0..2 * π, Real.log ‖z - (Real.cos θ : ℂ)‖ = ∫ θ in 0..2 * π,
      (Real.log ‖circleMap 0 1 θ - ξ‖ + Real.log ‖circleMap 0 1 θ - ξ⁻¹‖ - Real.log 2) := by
    refine intervalIntegral.integral_congr_ae ((ae_cos_ne z.re).mono fun θ hθ _ => ?_)
    have hne : ‖z - (Real.cos θ : ℂ)‖ ≠ 0 := by
      rw [norm_ne_zero_iff, sub_ne_zero]
      exact fun h => hθ (by rw [h, Complex.ofReal_re])
    have h := norm_joukowski_sub_cos hξ θ
    rw [hz] at h
    rw [h] at hne ⊢
    have hne' := (div_ne_zero_iff.1 hne).1
    rw [Real.log_div hne' two_ne_zero, Real.log_mul (left_ne_zero_of_mul hne')
      (right_ne_zero_of_mul hne')]
  have hcos (θ : ℝ) : 2 * ((Real.cos θ + 1) / 2) - 1 = Real.cos θ := by ring
  rw [integral_measureT_eq_integral_arcsineMeasure, smul_eq_mul,
    integral_arcsineMeasure_eq_intervalIntegral]
  simp only [hcos]
  rw [hcongr, intervalIntegral.integral_sub ((hint ξ).add (hint ξ⁻¹)) intervalIntegrable_const,
    intervalIntegral.integral_add (hint ξ) (hint ξ⁻¹), mul_sub, mul_add, havg, havg,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, inv_mul_cancel_left₀ (by positivity),
    norm_inv, posLog_eq_log (by rwa [abs_norm]),
    posLog_eq_zero_iff _ |>.2 (by rw [abs_inv, abs_norm]; exact inv_le_one_of_one_le₀ hξ1),
    add_zero]

/-- Chebyshev's measure divided by its total mass `π`, carried to the complex plane, is the image of
the arcsine law on `[0, 1]` under the parametrization `t ↦ -1 + t (1 - (-1))` of the segment
`[-1, 1]`. -/
theorem inv_pi_smul_map_ofReal_measureT :
    (ENNReal.ofReal π)⁻¹ • measureT.map ((↑) : ℝ → ℂ) =
      arcsineMeasure.map fun t : ℝ => (-1 : ℂ) + t • ((1 : ℂ) - -1) := by
  rw [measureT_eq_smul_map_arcsineMeasure, Measure.map_smul, smul_smul,
    ENNReal.inv_mul_cancel (by simpa using pi_pos) ENNReal.ofReal_ne_top, one_smul,
    Measure.map_map Complex.measurable_ofReal (by fun_prop)]
  · congr 1
    ext t
    rw [Function.comp_apply, Complex.real_smul]
    push_cast
    ring
  · exact Complex.measurable_ofReal.aemeasurable

end Polynomial.Chebyshev
