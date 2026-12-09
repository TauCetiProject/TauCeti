/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.InformationTheory.Hellinger.Basic
import TauCeti.Probability.Distributions.Gaussian.PDF

/-!
# The Hellinger affinity of two Gaussian laws on `ℝ`

For means `a, b ∈ ℝ` and variances `v, w ≥ 0`, not both `0`, the Hellinger affinity (the
Bhattacharyya coefficient) of `N(a, v)` and `N(b, w)` is
`√(2√(vw)/(v + w)) · exp(-(a - b)²/(4(v + w)))`. For equal means it is `√(2√(vw)/(v + w))`, which
depends only on the ratio `w/v`; for equal variances `v = w` it is `exp(-(a - b)²/(8v))`.

When both variances are positive, the affinity is `∫ √(φ_{a,v} φ_{b,w}) dx` for the Lebesgue
densities, and the integrand is a multiple of a Gaussian density
(`TauCeti.Probability.sqrt_gaussianPDFReal_mul_gaussianPDFReal`). When exactly one variance is
`0`, one law is a Dirac mass and the other has no atoms, so the laws are mutually singular and
the affinity and the formula both vanish. When both variances are `0` the formula fails at equal
means: the affinity of a Dirac mass with itself is `1`.

Through `TauCeti.sqHellinger`, these values give the squared Hellinger distances between the
factors of two product laws of independent Gaussian coordinates, whose summability decides, by
Kakutani's dichotomy, whether the product laws are equivalent or mutually singular.

## Main results

* `TauCeti.hellingerAffinity_gaussianReal_gaussianReal`: the Hellinger affinity of `N(a, v)` and
  `N(b, w)`.
* `TauCeti.hellingerAffinity_gaussianReal_gaussianReal_same_mean`: its value for equal means.

## References

* T. Kailath, *The divergence and Bhattacharyya distance measures in signal selection*, IEEE
  Transactions on Communication Technology 15 (1967), 52–60.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti

/-- The **Hellinger affinity of two Gaussian laws** on `ℝ`: for variances `v` and `w`, not both
`0`, the affinity of `N(a, v)` and `N(b, w)` is `√(2√(vw)/(v + w)) · exp(-(a - b)²/(4(v + w)))`.
For `v = w = 0` and `a = b` the affinity is `1` and the formula gives `0`. -/
theorem hellingerAffinity_gaussianReal_gaussianReal (a b : ℝ) {v w : ℝ≥0} (h : v ≠ 0 ∨ w ≠ 0) :
    hellingerAffinity (gaussianReal a v) (gaussianReal b w) =
      √(2 * √((v : ℝ) * w) / (v + w)) * Real.exp (-(a - b) ^ 2 / (4 * (v + w))) := by
  rcases eq_or_ne v 0 with rfl | hv
  · have := nullSingletonClass_gaussianReal (μ := b) (h.resolve_left (not_not.2 rfl))
    rw [gaussianReal_zero_var, hellingerAffinity_eq_zero_iff.2 (mutuallySingular_dirac _ _)]
    simp
  rcases eq_or_ne w 0 with rfl | hw
  · have := nullSingletonClass_gaussianReal (μ := a) hv
    rw [gaussianReal_zero_var, hellingerAffinity_eq_zero_iff.2
      (mutuallySingular_dirac _ _).symm]
    simp
  rw [hellingerAffinity_eq_integral (gaussianReal_absolutelyContinuous a hv)
      (gaussianReal_absolutelyContinuous b hw),
    integral_congr_ae (g := fun x ↦ √(2 * √((v : ℝ) * w) / (v + w)) *
      Real.exp (-(a - b) ^ 2 / (4 * (v + w))) *
        gaussianPDFReal ((w * a + v * b) / (v + w)) (2 * v * w / (v + w)) x),
    integral_const_mul, integral_gaussianPDFReal_eq_one _ (by positivity), mul_one]
  filter_upwards [rnDeriv_gaussianReal a v, rnDeriv_gaussianReal b w] with x ha hb
  rw [ha, hb, toReal_gaussianPDF, toReal_gaussianPDF,
    Probability.sqrt_gaussianPDFReal_mul_gaussianPDFReal]

/-- The Hellinger affinity of two Gaussian laws on `ℝ` with a common mean and variances `v` and
`w`, not both `0`, is `√(2√(vw)/(v + w))`. -/
theorem hellingerAffinity_gaussianReal_gaussianReal_same_mean (a : ℝ) {v w : ℝ≥0}
    (h : v ≠ 0 ∨ w ≠ 0) :
    hellingerAffinity (gaussianReal a v) (gaussianReal a w) = √(2 * √((v : ℝ) * w) / (v + w)) := by
  simp [hellingerAffinity_gaussianReal_gaussianReal a a h]

end TauCeti
