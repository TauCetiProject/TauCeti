/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Planar.Deformation
import TauCeti.Probability.Distributions.Gaussian.Planar.Mixture
import TauCeti.Probability.Distributions.Gaussian.QuadraticMixture

/-!
# The regular range of the planar Gaussian perimeter comparison

Fill the vertical lines over `(-x,x)` in an even hypograph of half-width `w`, and let
`a` denote the radius of the strip with the same Gaussian mass. The weighted perimeter
gap has nonpositive derivative unless both the height `f x` and the squared radial gap
`a² - x² - (f x)²` exceed `3/2`. Thus only the simultaneous large-height, large-gap
case requires additional geometric information about the hypograph.

The comparison uses just the nonincreasing part of the profile on `[x,w)`. The slope
estimate does not require differentiability or concavity.

## References

* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric
  sets*, Ann. Probab. 27 (1999), 1922–1938, Lemmas 11–12 and proof of Theorem 2.
-/

public section

open MeasureTheory ProbabilityTheory Set Real

namespace TauCeti.Probability.GaussianPlanar

/-- At height at most `3/2` or squared radial gap at most `3/2`, the weighted Gaussian
arc-length term dominates the sum of the mass and slope terms for every slope `k`. -/
theorem add_mul_gaussianPDFReal_le_of_stripRadius {w x : ℝ} {f : ℝ → ℝ}
    (hx : 0 ≤ x) (hxw : x ≤ w) (hanti : AntitoneOn f (Ico x w))
    (hgap : f x ≤ 3 / 2 ∨ stripRadius w f x ^ 2 - x ^ 2 ≤ f x ^ 2 + 3 / 2) (k : ℝ) :
    (stripRadius w f x ^ 2 - x ^ 2) * (1 - cdf (gaussianReal 0 1) (f x)) +
        k * x * gaussianPDFReal 0 1 (f x) ≤
      w * √(1 + k ^ 2) * gaussianPDFReal 0 1 (f x) := by
  have ha := (stripRadius_mem_Icc f hxw).1
  have hz := sub_nonneg.mpr (pow_le_pow_left₀ hx ha 2)
  apply add_mul_gaussianPDFReal_le_of_cdf_mixture_of_exp_le (hx.trans ha) _ _ k
  · rw [cdf_stripRadius]
    exact stripLevel_le_of_antitoneOn hxw hanti
  · simpa only [mul_pow, neg_mul, add_sub_assoc] using
      exp_neg_half_le_cdf_quadratic_mixture hgap hz

/-- The weighted perimeter gap is nonincreasing to first order outside the simultaneous
large-height and large-gap case. The graph integral may be improper at `w`. -/
theorem deriv_perimeterGap_nonpos_of_le {w x : ℝ} {f : ℝ → ℝ} (hx : 0 ≤ x) (hxw : x ≤ w)
    (hanti : AntitoneOn f (Ico x w))
    (hgap : f x ≤ 3 / 2 ∨ stripRadius w f x ^ 2 - x ^ 2 ≤ f x ^ 2 + 3 / 2)
    (hf : Measurable f) (hfx : DifferentiableAt ℝ f x) (hdfx : ContinuousAt (deriv f) x)
    (hi : IntervalIntegrable (fun t ↦ gaussianPDFReal 0 1 t * gaussianPDFReal 0 1 (f t) *
      √(1 + (deriv f t) ^ 2)) volume x w) :
    deriv (perimeterGap w f) x ≤ 0 := by
  rw [(hasDerivAt_perimeterGap hf hfx hdfx hi).deriv]
  apply mul_nonpos_of_nonneg_of_nonpos (gaussianPDFReal_nonneg _ _ _)
  have h := add_mul_gaussianPDFReal_le_of_stripRadius hx hxw hanti hgap (-deriv f x)
  rw [neg_sq] at h
  linarith only [h]

end TauCeti.Probability.GaussianPlanar
