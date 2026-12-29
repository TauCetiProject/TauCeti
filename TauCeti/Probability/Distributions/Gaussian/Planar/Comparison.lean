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
    (hf : Measurable f) (hfx : DifferentiableAt ℝ f x)
    (hB : HasDerivAt (boundaryIntegral w f)
      (-(gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 (f x) * √(1 + (deriv f x) ^ 2))) x) :
    deriv (perimeterGap w f) x ≤ 0 := by
  rw [(hasDerivAt_perimeterGap hf hfx hB).deriv]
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
  classical
  have haw := hab.trans hb
  -- Only the profile on `[a, w]` matters, and there it agrees with a measurable function.
  let g := (Ico a w).piecewise f fun _ ↦ f w
  have hg : Measurable g := by
    refine measurable_of_restrict_of_restrict_compl (s := Ico a w) measurableSet_Ico ?_ ?_
    · rw [domRestrict_piecewise]
      exact Antitone.measurable fun x y hxy ↦ hanti x.property y.property hxy
    · rw [domRestrict_piecewise_compl]
      exact measurable_const
  have hgf : EqOn g f (Icc a w) := fun x hx ↦ by
    rcases hx.2.eq_or_lt with rfl | hxw
    · simp [g]
    · exact piecewise_eq_of_mem _ _ _ ⟨hx.1, hxw⟩
  have htail {x} (hx : x ∈ Icc a w) : EqOn g f (uIoo x w) :=
    hgf.mono (uIoo_of_le hx.2 ▸ Ioo_subset_Icc_self.trans (Icc_subset_Icc_left hx.1))
  have hcongr {x} (hx : x ∈ Icc a w) : perimeterGap w g x = perimeterGap w f x :=
    perimeterGap_congr (hgf hx) (htail hx)
  have hanti' : AntitoneOn g (Ico a w) := hanti.congr (hgf.symm.mono Ico_subset_Icc_self)
  have hac' : AbsolutelyContinuousOnInterval g a b :=
    hac.congr (hgf.symm.mono (uIcc_of_le hab ▸ Icc_subset_Icc_right hb))
  have hi := intervalIntegrable_boundaryIntegral_integrand_of_antitoneOn
    (hanti'.mono (uIoo_of_le haw ▸ Ioo_subset_Ico_self))
  have hG := absolutelyContinuousOnInterval_perimeterGap hg.aemeasurable hac' hi
    (Icc_subset_uIcc ⟨hab, hb⟩)
  rw [← hcongr ⟨hab, hb⟩, ← hcongr ⟨le_rfl, haw⟩, ← sub_nonpos, ← hG.integral_deriv_eq_sub,
    intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  apply integral_nonpos_of_ae
  rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hac'.ae_differentiableAt, hi.ae_hasDerivAt_intervalIntegral_left right_mem_uIcc]
    with x hdx hB hx
  have hxw : x ∈ Icc a w := ⟨hx.1.le, hx.2.le.trans hb⟩
  rw [← boundaryIntegral_def] at hB
  refine deriv_perimeterGap_nonpos_of_le (ha.trans hx.1.le) hxw.2
    (hanti'.mono (Ico_subset_Ico_left hx.1.le)) ?_ hg
    (hdx (Icc_subset_uIcc ⟨hx.1.le, hx.2.le⟩)) (hB (Icc_subset_uIcc hxw))
  simpa only [hgf hxw, stripRadius_congr (htail hxw)] using hgap x hx

end TauCeti.Probability.GaussianPlanar
