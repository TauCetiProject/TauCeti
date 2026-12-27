/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Planar.Deformation
import TauCeti.Analysis.Convex.ContinuousFDeriv
import TauCeti.Analysis.Convex.Quasiconvex

/-!
# From the planar deformation to the Gaussian perimeter comparison

Filling the vertical lines over `(-x, x)`, with `x` increasing to `w`, deforms the hypograph of an
even profile on `(-w, w)` into the strip of half-width `w`. If the boundary comparison
`perimeterGap w f` has nonpositive derivative along the deformation, integrating it bounds the
Gaussian perimeter of the hypograph from below by that of the centered strip of equal mass.

The perimeter includes the vertical sides at `±w`, which are present when the profile has a finite
limit there. Their Gaussian length enters through the limit `c` of `Φ(f(x))` as `x` tends to `w`,
which is zero exactly when the profile tends to minus infinity.

For an even differentiable concave profile, monotonicity on `[0, w)` and continuity of the
derivative are automatic, and the graph has finite Gaussian length even if it is infinitely steep
at `±w`.

## References

* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric sets*,
  Ann. Probab. 27 (1999), 1922–1938, proof of Theorem 2, pp. 1934–1935.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace TauCeti.Probability.GaussianPlanar

/-- **Integrating the planar perimeter comparison.** Let `f` be nonincreasing and continuously
differentiable on `[b, w)`, let `Φ(f(x))` tend to `c` at `w`, and suppose that `perimeterGap w f`
has nonpositive derivative on `(b, w)`. Then `a φ(a)`, for the strip radius `a` at stage `b`, is at
most `w` times the Gaussian length of the graph over `(b, w)` and of the vertical side at `w`,
plus `b` times the Gaussian length of the vertical side at `b`. -/
theorem stripRadius_mul_gaussianPDFReal_le_of_deriv_perimeterGap_nonpos {w b c : ℝ} {f : ℝ → ℝ}
    (hf : Measurable f) (hbw : b < w) (hanti : AntitoneOn f (Ioo b w))
    (hd : ∀ x ∈ Ico b w, DifferentiableAt ℝ f x) (hdc : ∀ x ∈ Ico b w, ContinuousAt (deriv f) x)
    (hlim : Tendsto (fun x ↦ cdf (gaussianReal 0 1) (f x)) (𝓝[<] w) (𝓝 c))
    (hgap : ∀ x ∈ Ioo b w, deriv (perimeterGap w f) x ≤ 0) :
    stripRadius w f b * gaussianPDFReal 0 1 (stripRadius w f b) ≤
      w * (boundaryIntegral w f b + c * gaussianPDFReal 0 1 w) +
        b * (1 - cdf (gaussianReal 0 1) (f b)) * gaussianPDFReal 0 1 b := by
  have hdiff (x : ℝ) (hx : x ∈ Ico b w) : DifferentiableAt ℝ (perimeterGap w f) x :=
    (hasDerivAt_perimeterGap hf (hd x hx) (hdc x hx)
      (intervalIntegrable_boundaryIntegral_of_antitoneOn hf hx.2.le
        (hanti.mono (Ioo_subset_Ioo_left hx.1)))).differentiableAt
  have hmono : AntitoneOn (perimeterGap w f) (Ico b w) :=
    antitoneOn_of_deriv_nonpos (convex_Ico b w)
      (fun x hx ↦ (hdiff x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hdiff x (interior_subset hx)).differentiableWithinAt)
      (by simpa only [interior_Ico] using hgap)
  have h : -(w * (c * gaussianPDFReal 0 1 w)) ≤ perimeterGap w f b := by
    refine le_of_tendsto (tendsto_perimeterGap_nhdsLT_of_tendsto_cdf hbw hlim
      (intervalIntegrable_boundaryIntegral_of_antitoneOn hf hbw.le hanti)) ?_
    filter_upwards [Ico_mem_nhdsLT hbw] with x hx
    exact hmono ⟨le_rfl, hbw⟩ hx hx.1
  simp only [perimeterGap_def] at h
  linarith

/-- **Integrating the planar perimeter comparison for a concave profile.** Let `f` be an even
differentiable concave profile on `(-w, w)` such that `Φ(f(x))` tends to `c` at `w`, and let
`p = stripRadius w f 0` be the half-width of the centered strip with the Gaussian mass of its
hypograph. If `perimeterGap w f` has nonpositive derivative on `(0, w)`, then `p φ(p)` is at most
`w` times the Gaussian half-perimeter of the hypograph, vertical sides included. -/
theorem stripRadius_mul_gaussianPDFReal_le_mul_boundaryIntegral_add_of_concaveOn {w c : ℝ}
    {f : ℝ → ℝ} (hf : Measurable f) (hw : 0 < w) (hconc : ConcaveOn ℝ (Ioo (-w) w) f)
    (heven : ∀ t ∈ Ioo (-w) w, f (-t) = f t) (hd : DifferentiableOn ℝ f (Ioo (-w) w))
    (hlim : Tendsto (fun x ↦ cdf (gaussianReal 0 1) (f x)) (𝓝[<] w) (𝓝 c))
    (hgap : ∀ x ∈ Ioo 0 w, deriv (perimeterGap w f) x ≤ 0) :
    stripRadius w f 0 * gaussianPDFReal 0 1 (stripRadius w f 0) ≤
      w * (boundaryIntegral w f 0 + c * gaussianPDFReal 0 1 w) := by
  have hnhds (x : ℝ) (hx : x ∈ Ico 0 w) : Ioo (-w) w ∈ 𝓝 x :=
    Ioo_mem_nhds (by linarith [hx.1]) hx.2
  have hanti : AntitoneOn f (Ioo 0 w) :=
    (hconc.quasiconcaveOn.antitoneOn_of_even (fun t ht ↦ ⟨neg_lt_neg ht.2, neg_lt.1 ht.1⟩)
      heven).mono fun t ht ↦ ⟨⟨by linarith [ht.1], ht.2⟩, ht.1.le⟩
  have hdc (x : ℝ) (hx : x ∈ Ico 0 w) : ContinuousAt (deriv f) x := by
    have h := (hconc.neg.continuousOn_fderiv isOpen_Ioo hd.neg).continuousAt (hnhds x hx)
    simpa [Function.comp_def, fderiv_neg] using
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.continuousAt.comp h).neg
  simpa using stripRadius_mul_gaussianPDFReal_le_of_deriv_perimeterGap_nonpos hf hw hanti
    (fun x hx ↦ hd.differentiableAt (hnhds x hx)) hdc hlim hgap

end TauCeti.Probability.GaussianPlanar
