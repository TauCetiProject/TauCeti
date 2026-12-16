/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
public import TauCeti.Probability.Distributions.Arcsine.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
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
* `TauCeti.Probability.integral_pow_map_arcsineMeasure_four_mul_sub_two`: through
  `∫ cos^n`, the moments of the arcsine law on `[-2, 2]`, the image of `arcsineMeasure` under
  `t ↦ 4 * t - 2`, are the central binomial coefficients `C(2k, k)` in even degree `2k` and
  vanish in odd degree.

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

namespace TauCeti.Probability

/-- The `n`-th moment of the arcsine law on `[-2, 2]` is `2ⁿ / π` times `∫₀^π cos^n θ dθ`. -/
private theorem integral_pow_map_arcsineMeasure_eq_integral_cos_pow (n : ℕ) :
    ∫ x, x ^ n ∂arcsineMeasure.map (fun t ↦ 4 * t - 2) =
      2 ^ n / π * ∫ θ in 0..π, cos θ ^ n := by
  have hT := Polynomial.Chebyshev.integral_measureT_eq_integral_arcsineMeasure (fun x : ℝ ↦ x ^ n)
  rw [Polynomial.Chebyshev.integral_measureT_eq_integral_cos, smul_eq_mul] at hT
  rw [integral_map (by fun_prop) (by fun_prop), hT, ← mul_assoc, div_mul_cancel₀ _ pi_ne_zero,
    ← integral_const_mul]
  congr 1 with t
  rw [← mul_pow]
  ring

/-- The moments `a_n` of the arcsine law on `[-2, 2]` satisfy the recursion
`(n + 2) a_{n+2} = 4 (n + 1) a_n`, from the reduction formula for `∫₀^π cos^n`. -/
theorem mul_integral_pow_add_two_map_arcsineMeasure_four_mul_sub_two (n : ℕ) :
    ((n : ℝ) + 2) * ∫ x, x ^ (n + 2) ∂arcsineMeasure.map (fun t ↦ 4 * t - 2) =
      4 * ((n : ℝ) + 1) * ∫ x, x ^ n ∂arcsineMeasure.map (fun t ↦ 4 * t - 2) := by
  rw [integral_pow_map_arcsineMeasure_eq_integral_cos_pow,
    integral_pow_map_arcsineMeasure_eq_integral_cos_pow, integral_cos_pow]
  simp only [sin_pi, sin_zero, mul_zero, sub_zero, zero_div, zero_add]
  have : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

/-- **The moments of the arcsine law on `[-2, 2]`** are the central binomial coefficients:
`∫ x ^ (2k) = C(2k, k)` and the odd moments vanish, for the image of the arcsine law on `[0, 1]`
under `t ↦ 4 t - 2`, of density `π⁻¹ (4 - x²)^(-1/2)` on `(-2, 2)`
(`TauCeti.Probability.arcsineMeasure_map_four_mul_sub_two_eq_withDensity`). -/
theorem integral_pow_map_arcsineMeasure_four_mul_sub_two (n : ℕ) :
    ∫ x, x ^ n ∂arcsineMeasure.map (fun t ↦ 4 * t - 2) =
      if Even n then ((n / 2).centralBinom : ℝ) else 0 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simpa using integral_pow_map_arcsineMeasure_eq_integral_cos_pow 1
  | more n ih _ =>
    have h := mul_integral_pow_add_two_map_arcsineMeasure_four_mul_sub_two n
    have hn : (n : ℝ) + 2 ≠ 0 := by positivity
    rw [ih] at h
    refine mul_left_cancel₀ hn (h.trans ?_)
    by_cases he : Even n
    · obtain ⟨k, rfl⟩ := he
      rw [ite_eq_left ⟨k, rfl⟩, ite_eq_left ⟨k + 1, by ring⟩, show (k + k + 2) / 2 = k + 1 by omega,
        show (k + k) / 2 = k by omega]
      have hc : ((k : ℝ) + 1) * (k + 1).centralBinom = 2 * (2 * k + 1) * k.centralBinom := by
        exact_mod_cast Nat.succ_mul_centralBinom_succ k
      push_cast
      linear_combination (-2 : ℝ) * hc
    · rw [ite_eq_right he, ite_eq_right (by simpa [Nat.even_add] using he)]
      simp

end TauCeti.Probability
