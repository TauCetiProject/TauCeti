/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import TauCeti.Analysis.Complex.Approximation.BernsteinWalsh
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Arcsine.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.Trigonometric.LogAbsCosSubCos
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

/-- **The logarithmic potential of Chebyshev's measure.** For every complex `z`,
`∫ log ‖z - x‖ / √(1 - x²) dx` over `[-1, 1]` is `π (log ‖z + √(z - 1) √(z + 1)‖ - log 2)`. -/
theorem integral_log_norm_sub_measureT (z : ℂ) :
    ∫ x : ℝ, Real.log ‖z - x‖ ∂measureT =
      π * (Real.log ‖z + Complex.sqrt (z - 1) * Complex.sqrt (z + 1)‖ - Real.log 2) := by
  set ξ := z + Complex.sqrt (z - 1) * Complex.sqrt (z + 1)
  have hz : (ξ + ξ⁻¹) / 2 = z := Complex.joukowski_add_sqrt_mul_sqrt z
  have hξ1 : 1 ≤ ‖ξ‖ := Complex.one_le_norm_add_sqrt_mul_sqrt z
  have h₁ : log⁺ ‖ξ‖ = Real.log ‖ξ‖ := posLog_eq_log (by rwa [abs_norm])
  have h₂ : log⁺ ‖ξ⁻¹‖ = 0 := by
    rw [posLog_eq_zero_iff, norm_inv, abs_inv, abs_norm]
    exact inv_le_one_of_one_le₀ hξ1
  have hint := integral_log_norm_joukowski_sub_cos ξ
  rw [hz, h₁, h₂, add_zero] at hint
  have hcos (θ : ℝ) : 2 * ((Real.cos θ + 1) / 2) - 1 = Real.cos θ := by ring
  rw [integral_measureT_eq_integral_arcsineMeasure, smul_eq_mul,
    integral_arcsineMeasure_eq_intervalIntegral]
  simp only [hcos]
  rw [hint, inv_mul_cancel_left₀ (by positivity)]

end Polynomial.Chebyshev
