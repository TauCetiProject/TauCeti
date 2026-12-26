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
-/

public section

open MeasureTheory ProbabilityTheory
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

end TauCeti.Probability
