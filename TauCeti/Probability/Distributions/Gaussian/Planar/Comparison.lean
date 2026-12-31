/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Planar.Deformation
import TauCeti.Probability.Distributions.Gaussian.Planar.Mixture
import TauCeti.Probability.Distributions.Gaussian.QuadraticMixture
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# The regular range of the planar Gaussian perimeter comparison

Fill the vertical lines over `(-x,x)` in an even hypograph of half-width `w`, and let
`a` denote the radius of the strip with the same Gaussian mass. The weighted perimeter
gap has nonpositive derivative unless both the height `f x` and the squared radial gap
`a² - x² - (f x)²` exceed `3/2`. Thus only the simultaneous large-height, large-gap
case requires additional geometric information about the hypograph.
Integrating the derivative bound compares the gap at two points of the regular range.

The comparison uses just the nonincreasing part of the profile on `[x,w)`. The slope
estimate does not require differentiability or concavity, and the integrated comparison
needs only absolute continuity between the two points.

## References

* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric
  sets*, Ann. Probab. 27 (1999), 1922–1938, Lemmas 11–12 and proof of Theorem 2.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology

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
large-height and large-gap case. The profile is nonincreasing on `[x,w)`, almost everywhere
measurable near `x` and differentiable at `x`, and the graph integral has its expected derivative
at `x`. This integral may be improper at `w`, and nothing is assumed about the profile away from
`[x,w)` and a neighborhood of `x`. -/
theorem deriv_perimeterGap_nonpos_of_le {w x : ℝ} {f : ℝ → ℝ} (hx : 0 ≤ x) (hxw : x ≤ w)
    (hanti : AntitoneOn f (Ico x w))
    (hgap : f x ≤ 3 / 2 ∨ stripRadius w f x ^ 2 - x ^ 2 ≤ f x ^ 2 + 3 / 2)
    (hfm : StronglyMeasurableAtFilter f (𝓝 x)) (hfx : DifferentiableAt ℝ f x)
    (hB : HasDerivAt (boundaryIntegral w f)
      (-(gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 (f x) * √(1 + (deriv f x) ^ 2))) x) :
    deriv (perimeterGap w f) x ≤ 0 := by
  have hf : AEMeasurable f (volume.restrict (uIoc x w)) := by
    rw [uIoc_of_le hxw, ← restrict_Ico_eq_restrict_Ioc]
    exact aemeasurable_restrict_of_antitoneOn measurableSet_Ico hanti
  rw [(hasDerivAt_perimeterGap hf hfm hfx hB).deriv]
  apply mul_nonpos_of_nonneg_of_nonpos (gaussianPDFReal_nonneg _ _ _)
  have h := add_mul_gaussianPDFReal_le_of_stripRadius hx hxw hanti hgap (-deriv f x)
  rw [neg_sq] at h
  linarith only [h]

/-- **The integrated comparison in the regular range.** The weighted perimeter gap at `b` is at
most its value at `a` if every point between them lies outside the simultaneous large-height and
large-gap case. The profile is nonincreasing on `[a,w)` and absolutely continuous on `[a,b]`, so it
may have corners, and the graph integral may be improper at `w`. -/
theorem perimeterGap_le_of_le {w a b : ℝ} {f : ℝ → ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ w)
    (hac : AbsolutelyContinuousOnInterval f a b) (hanti : AntitoneOn f (Ico a w))
    (hgap : ∀ x ∈ Ioo a b, f x ≤ 3 / 2 ∨ stripRadius w f x ^ 2 - x ^ 2 ≤ f x ^ 2 + 3 / 2) :
    perimeterGap w f b ≤ perimeterGap w f a := by
  have haw := hab.trans hb
  have hfI := aemeasurable_restrict_of_antitoneOn (μ := volume) measurableSet_Ico hanti
  have hi := intervalIntegrable_boundaryIntegral_integrand_of_antitoneOn
    (hanti.mono (uIoo_of_le haw ▸ Ioo_subset_Ico_self))
  refine perimeterGap_le_of_ae_deriv_nonpos hab hb
    (by rwa [uIoc_of_le haw, ← restrict_Ico_eq_restrict_Ioc]) hac hi ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hac.ae_differentiableAt, hi.ae_hasDerivAt_intervalIntegral_left right_mem_uIcc]
    with x hdx hB hx
  have hxw : x ∈ Icc a w := ⟨hx.1.le, hx.2.le.trans hb⟩
  rw [← boundaryIntegral_def] at hB
  exact deriv_perimeterGap_nonpos_of_le (ha.trans hx.1.le) hxw.2
    (hanti.mono (Ico_subset_Ico_left hx.1.le)) (hgap x hx)
    ⟨Ico a w, Ico_mem_nhds hx.1 (hx.2.trans_le hb), hfI.aestronglyMeasurable⟩
    (hdx (Icc_subset_uIcc ⟨hx.1.le, hx.2.le⟩)) (hB (Icc_subset_uIcc hxw))

end TauCeti.Probability.GaussianPlanar
