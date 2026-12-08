/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
public import TauCeti.Probability.Distributions.Arcsine.Basic
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Measure
import TauCeti.Probability.Distributions.Beta.Symmetric

/-!
# The Chebyshev weight is the arcsine law

The Chebyshev weight `Polynomial.Chebyshev.measureT` is `dx / √(1 - x²)` on `(-1, 1)`, of total
mass `π`, and `π⁻¹ • measureT` is the arcsine law on `[-1, 1]`. This file identifies it with the
arcsine law `TauCeti.Probability.arcsineMeasure` on `[0, 1]`, the beta law of shapes
`(1 / 2, 1 / 2)`, transported to `[-1, 1]` by `t ↦ 2 * t - 1`. Every statement about one of the
two laws, such as its moments, its distribution function or its realizations as `(1 + cos θ) / 2`,
thereby becomes a statement about the other.

## Main statements

* `Polynomial.Chebyshev.measureT_eq_smul_map_arcsineMeasure`: `measureT` is `π` times the image of
  `arcsineMeasure` under `t ↦ 2 * t - 1`.
* `Polynomial.Chebyshev.integral_measureT_eq_integral_arcsineMeasure`: in integral form,
  `∫ x, f x ∂measureT = π • ∫ t, f (2 * t - 1) ∂arcsineMeasure` for every `f`.

## References

* G. Szegő, *Orthogonal Polynomials*, 4th ed., AMS Colloquium Publications 23 (1975), §1.12
  (the Chebyshev weight `(1 - x²)^(-1/2)`).
* N. L. Johnson, S. Kotz, N. Balakrishnan, *Continuous Univariate Distributions*, vol. 2,
  2nd ed., Wiley, 1995, Chapter 25 (the arcsine law as the beta law of shapes `(1/2, 1/2)`).
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace Polynomial.Chebyshev

open TauCeti.Probability

/-- **The Chebyshev weight is the arcsine law.** The Chebyshev measure `measureT`, of density
`√(1 - x²)⁻¹` on `(-1, 1)`, is `π` times the image of the arcsine law on `[0, 1]` under the
affine map `t ↦ 2 * t - 1` onto `[-1, 1]`. -/
theorem measureT_eq_smul_map_arcsineMeasure :
    measureT = ENNReal.ofReal π • arcsineMeasure.map (fun t ↦ 2 * t - 1) := by
  -- The image of the arcsine law under `t ↦ 2 * t - 1` has density `π⁻¹ * √(1 - x²)⁻¹` on
  -- `(-1, 1)`, the centred beta density at shape `1 / 2`.
  have hmap : arcsineMeasure.map (fun t ↦ 2 * t - 1) =
      (volume.restrict (Set.Ioo (-1) 1)).withDensity
        fun x ↦ ENNReal.ofReal (π⁻¹ * √(1 - x ^ 2)⁻¹) := by
    have hbeta : beta (1 / 2) (1 / 2) = π := by
      norm_num [beta, Gamma_one_half_eq, mul_self_sqrt pi_pos.le]
    rw [arcsineMeasure_eq_betaMeasure, show (fun t : ℝ ↦ 2 * t - 1) = fun t ↦ -1 + 2 * t by
        funext t; ring, betaMeasure_map_centered_eq_withDensity,
      withDensity_indicator measurableSet_Ioo]
    refine withDensity_congr_ae
      ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun x hx ↦ ?_))
    have hx : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    dsimp only
    rw [hbeta, show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num, rpow_neg hx, ← sqrt_eq_rpow,
      ← sqrt_inv, div_eq_inv_mul]
  have := (arcsineMeasure.map fun t : ℝ ↦ 2 * t - 1).smul_finite
    (ENNReal.ofReal_ne_top (r := π))
  -- Both measures are finite, so it suffices to compare integrals of bounded continuous `f`.
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  have hmeas : Measurable fun x : ℝ ↦ ENNReal.ofReal (π⁻¹ * √(1 - x ^ 2)⁻¹) := by
    fun_prop
  rw [integral_measureT, integral_smul_measure, ENNReal.toReal_ofReal pi_pos.le, hmap,
    integral_withDensity_eq_integral_toReal_smul hmeas (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo, smul_eq_mul,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
  rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel₀ pi_pos.ne', one_mul, mul_comm]

/-- **Integrals against the Chebyshev weight are arcsine expectations.** For every function `f`,
`∫ x, f x ∂measureT = π • ∫ t, f (2 * t - 1) ∂arcsineMeasure`. No integrability is assumed:
both sides vanish together when `f` is not integrable. -/
theorem integral_measureT_eq_integral_arcsineMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ x, f x ∂measureT = π • ∫ t, f (2 * t - 1) ∂arcsineMeasure := by
  have hemb : MeasurableEmbedding fun t : ℝ ↦ 2 * t - 1 :=
    (measurableEmbedding_subRight 1).comp (measurableEmbedding_mulLeft₀ two_ne_zero)
  rw [measureT_eq_smul_map_arcsineMeasure, integral_smul_measure, ENNReal.toReal_ofReal pi_pos.le,
    hemb.integral_map]

end Polynomial.Chebyshev
