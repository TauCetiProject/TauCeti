/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.PDF
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# The Chapman–Kolmogorov identity for real Gaussian densities

Write `p_v(a, x)` for the density at `x` of the Gaussian law of mean `a` and variance `v`, Mathlib's
`gaussianPDFReal a v x`. By `TauCeti.Probability.gaussianPDFReal_mul_gaussianPDFReal`, the product
`p_v(a, x) p_w(x, b)` is `p_{v+w}(a, b)` times a Gaussian density in the intermediate point `x`, of
mean `(w a + v b) / (v + w)`. This file integrates the product, and the product times `x`, over the
intermediate point.

## Main results

* `TauCeti.Probability.integral_gaussianPDFReal_mul_gaussianPDFReal`: the Chapman–Kolmogorov
  identity `∫ p_v(a, x) p_w(x, b) dx = p_{v+w}(a, b)` for nonzero `v` and `w`.
* `TauCeti.Probability.integral_mul_gaussianPDFReal_mul_gaussianPDFReal`: for nonzero `v` and `w`,
  `∫ x p_v(a, x) p_w(x, b) dx = (w a + v b) / (v + w) p_{v+w}(a, b)`.
* `TauCeti.Probability.integral_sq_gaussianPDFReal_mul_gaussianPDFReal`: the square integral
  `∫ (p_v(a, x) p_w(x, b))² dx = (4 π √(v w))⁻¹ p_{(v+w)/2}(a, b)`.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace TauCeti.Probability

/-- The product `x ↦ p_v(a, x) p_w(x, b)` of two Gaussian densities is integrable. -/
theorem integrable_gaussianPDFReal_mul_gaussianPDFReal (a b : ℝ) (v w : ℝ≥0) :
    Integrable fun x ↦ gaussianPDFReal a v x * gaussianPDFReal x w b := by
  simp_rw [gaussianPDFReal_mul_gaussianPDFReal]
  exact (integrable_gaussianPDFReal _ _).const_mul _

/-- **The Chapman–Kolmogorov identity** `∫ p_v(a, x) p_w(x, b) dx = p_{v+w}(a, b)` for Gaussian
densities of nonzero variances. -/
theorem integral_gaussianPDFReal_mul_gaussianPDFReal (a b : ℝ) {v w : ℝ≥0} (hv : v ≠ 0)
    (hw : w ≠ 0) :
    ∫ x, gaussianPDFReal a v x * gaussianPDFReal x w b = gaussianPDFReal a (v + w) b := by
  simp_rw [gaussianPDFReal_mul_gaussianPDFReal]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ (by positivity), mul_one]

/-- The product `x ↦ x p_v(a, x) p_w(x, b)` is integrable. -/
theorem integrable_mul_gaussianPDFReal_mul_gaussianPDFReal (a b : ℝ) (v w : ℝ≥0) :
    Integrable fun x ↦ x * (gaussianPDFReal a v x * gaussianPDFReal x w b) := by
  simp_rw [gaussianPDFReal_mul_gaussianPDFReal, mul_left_comm _ (gaussianPDFReal a _ b)]
  simpa using (integrable_eval_mul_gaussianPDFReal _ _ .X).const_mul _

/-- The first moment of the product of two Gaussian densities of nonzero variances over the
intermediate point: `∫ x p_v(a, x) p_w(x, b) dx = (w a + v b) / (v + w) p_{v+w}(a, b)`. -/
theorem integral_mul_gaussianPDFReal_mul_gaussianPDFReal (a b : ℝ) {v w : ℝ≥0} (hv : v ≠ 0)
    (hw : w ≠ 0) :
    ∫ x, x * (gaussianPDFReal a v x * gaussianPDFReal x w b) =
      (w * a + v * b) / (v + w) * gaussianPDFReal a (v + w) b := by
  simp_rw [gaussianPDFReal_mul_gaussianPDFReal, mul_left_comm _ (gaussianPDFReal a _ b)]
  rw [integral_const_mul, integral_mul_gaussianPDFReal _ (by positivity), mul_comm]

/-- The square of a Gaussian density is a multiple of the density of half the variance:
`p_v(a, x)² = (2 √(π v))⁻¹ p_{v/2}(a, x)`. For `v = 0` both sides are `0`. -/
theorem sq_gaussianPDFReal (a x : ℝ) (v : ℝ≥0) :
    gaussianPDFReal a v x ^ 2 = (2 * √(π * v))⁻¹ * gaussianPDFReal a (v / 2) x := by
  simp only [gaussianPDFReal, NNReal.coe_div, NNReal.coe_ofNat]
  have hconst : ((√(2 * π * v))⁻¹) ^ 2 = (2 * √(π * v))⁻¹ * (√(2 * π * (v / 2)))⁻¹ := by
    rw [show 2 * π * ((v : ℝ) / 2) = π * v by ring, ← mul_inv, mul_assoc 2 √_,
      Real.mul_self_sqrt (by positivity), inv_pow, Real.sq_sqrt (by positivity), mul_assoc]
  have hexp : rexp (-(x - a) ^ 2 / (2 * v)) ^ 2 = rexp (-(x - a) ^ 2 / (2 * (v / 2))) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [mul_pow, hconst, hexp, mul_assoc]

/-- The product of two Gaussian transition densities is square integrable in the intermediate
point. -/
theorem integrable_sq_gaussianPDFReal_mul_gaussianPDFReal (a b : ℝ) (v w : ℝ≥0) :
    Integrable fun x ↦ (gaussianPDFReal a v x * gaussianPDFReal x w b) ^ 2 := by
  simp_rw [mul_pow, sq_gaussianPDFReal, mul_mul_mul_comm _ (gaussianPDFReal a _ _)]
  exact (integrable_gaussianPDFReal_mul_gaussianPDFReal a b _ _).const_mul _

/-- The square integral of the product of two Gaussian transition densities over the intermediate
point: `∫ (p_v(a, x) p_w(x, b))² dx = (4 π √(v w))⁻¹ p_{(v+w)/2}(a, b)`. For `v = 0` or `w = 0` both
sides are `0`. -/
theorem integral_sq_gaussianPDFReal_mul_gaussianPDFReal (a b : ℝ) (v w : ℝ≥0) :
    ∫ x, (gaussianPDFReal a v x * gaussianPDFReal x w b) ^ 2 =
      (4 * π * √(v * w))⁻¹ * gaussianPDFReal a ((v + w) / 2) b := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  simp_rw [mul_pow, sq_gaussianPDFReal, mul_mul_mul_comm _ (gaussianPDFReal a _ _)]
  rw [integral_const_mul, integral_gaussianPDFReal_mul_gaussianPDFReal a b (by positivity)
    (by positivity), ← add_div]
  congr 1
  rw [← mul_inv, mul_mul_mul_comm, ← Real.sqrt_mul (by positivity),
    show π * (v : ℝ) * (π * w) = π ^ 2 * (v * w) by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)]
  ring

end TauCeti.Probability
