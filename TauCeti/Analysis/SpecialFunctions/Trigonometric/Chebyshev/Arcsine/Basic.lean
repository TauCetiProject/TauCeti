/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
public import TauCeti.Probability.Distributions.Arcsine.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Measure
import TauCeti.Probability.Distributions.Arcsine.PDF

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
  rw [TauCeti.chebyshevMeasureT_eq_withDensity, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    arcsineMeasure_map_two_mul_sub_one_eq_withDensity,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext x
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul pi_pos.le, ← mul_assoc,
    mul_inv_cancel₀ pi_pos.ne', one_mul]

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
