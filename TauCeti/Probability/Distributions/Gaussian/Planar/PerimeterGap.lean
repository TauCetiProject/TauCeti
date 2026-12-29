/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Planar.Deformation
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.Quasiconvex
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Local

/-!
# From the planar deformation to the Gaussian perimeter comparison

Let `f` be an even concave profile on `(-w, w)`. Filling the vertical lines over `(-x, x)`, with
`x` increasing to `w`, deforms the hypograph of `f` into the strip of half-width `w`. Write `Φ` and
`φ` for the standard normal distribution function and density, let `p = stripRadius w f 0` be the
half-width of the centered strip with the Gaussian mass of the hypograph, and let `c` be the limit
of `Φ(f(x))` as `x` tends to `w`. If the boundary comparison `perimeterGap w f` has nonpositive
derivative almost everywhere on `(0, w)`, integrating it gives the inequality
`p φ(p) ≤ w (∫ t in 0..w, φ(t) φ(f(t)) √(1 + f'(t)²) + c φ(w))`.

The two sides are half-perimeters weighted by the half-widths `p` and `w`. The strip has Gaussian
half-perimeter `φ(p)`. For the hypograph, the integral is the contribution of the graph and `c φ(w)`
is that of the vertical sides at `±w`, which is zero exactly when the profile tends to minus
infinity there. Since `p ≤ w`, the weighted inequality is weaker than a comparison of the perimeters
themselves.

The inequality holds from any stage `b < w`, with a further term for the vertical side at `b`,
whenever `perimeterGap w f` is nonincreasing on `[b, w)`, the Gaussian arc-length density is
integrable on `(b, w)` and `Φ(f(x))` converges at `w`
(`stripRadius_mul_gaussianPDFReal_le_of_antitoneOn_perimeterGap`). This needs neither evenness nor
concavity, and no differentiability of the profile. Two criteria give the monotonicity from the
derivative of `perimeterGap w f`:

* The derivative is nonpositive on `(b, w)`, and the profile is continuously differentiable on
  `(b, w)` and continuous from the right at `b`. Nothing is assumed outside `[b, w)`.
* The derivative is nonpositive almost everywhere on `(0, w)`, and the profile is even and concave
  on `(-w, w)`. The profile may have corners, since it is absolutely continuous on compact
  subintervals, and monotonicity on `[0, w)` makes the density integrable even if the graph is
  infinitely steep at `±w`.

## References

* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric sets*,
  Ann. Probab. 27 (1999), 1922–1938, proof of Theorem 2, pp. 1934–1935.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace TauCeti.Probability.GaussianPlanar

/-- The boundary comparison is continuous from the right at `b` if the profile is, provided that the
profile is almost everywhere measurable and has an integrable Gaussian arc-length density between
`b` and `w`. -/
private theorem continuousWithinAt_perimeterGap {w b : ℝ} {f : ℝ → ℝ} (hbw : b < w)
    (hf : AEMeasurable f (volume.restrict (uIoc b w))) (hfb : ContinuousWithinAt f (Ici b) b)
    (hi : IntervalIntegrable (fun t ↦ gaussianPDFReal 0 1 t * gaussianPDFReal 0 1 (f t) *
      Real.sqrt (1 + (deriv f t) ^ 2)) volume b w) :
    ContinuousWithinAt (perimeterGap w f) (Ico b w) b := by
  have hsub : Ico b w ⊆ uIcc b w := uIcc_of_le hbw.le ▸ Ico_subset_Icc_self
  have hB : ContinuousWithinAt (boundaryIntegral w f) (Ico b w) b :=
    (continuousOn_boundaryIntegral hi b left_mem_uIcc).mono hsub
  have hr : ContinuousWithinAt (stripRadius w f) (Ico b w) b :=
    ((absolutelyContinuousOnInterval_stripRadius hf).continuousOn b left_mem_uIcc).mono hsub
  have hΦ : ContinuousWithinAt (fun x ↦ cdf (gaussianReal 0 1) (f x)) (Ico b w) b :=
    (hasDerivAt_cdf_gaussianReal 0 one_ne_zero (f b)).continuousAt.comp_continuousWithinAt
      (hfb.mono Ico_subset_Ici_self)
  have hφ (t : ℝ) := (hasDerivAt_gaussianPDFReal 0 1 t).continuousAt
  rw [perimeterGap_def]
  exact ((hB.const_mul w).add ((continuousWithinAt_id.mul (hΦ.const_sub 1)).mul
    (hφ b).continuousWithinAt)).sub (hr.mul ((hφ _).comp_continuousWithinAt hr))

/-- If `perimeterGap w f` is nonincreasing on `[b, w)` and `Φ(f(x))` tends to `c` at `w`, then
`a φ(a)`, for the strip radius `a` at stage `b`, is at most `w` times the graph integral over
`(b, w)`, plus the endpoint terms `w c φ(w)` and `b (1 - Φ(f(b))) φ(b)`. For sufficiently regular
profiles, for instance those continuous on `[b, w)` and continuously differentiable on `(b, w)`,
the graph integral is the Gaussian length of the graph, and the endpoint terms are `w` and `b`
times the Gaussian lengths of the vertical sides at `w` and `b`. -/
theorem stripRadius_mul_gaussianPDFReal_le_of_antitoneOn_perimeterGap {w b c : ℝ} {f : ℝ → ℝ}
    (hbw : b < w)
    (hi : IntervalIntegrable (fun t ↦ gaussianPDFReal 0 1 t * gaussianPDFReal 0 1 (f t) *
      Real.sqrt (1 + (deriv f t) ^ 2)) volume b w)
    (hlim : Tendsto (fun x ↦ cdf (gaussianReal 0 1) (f x)) (𝓝[<] w) (𝓝 c))
    (hmono : AntitoneOn (perimeterGap w f) (Ico b w)) :
    stripRadius w f b * gaussianPDFReal 0 1 (stripRadius w f b) ≤
      w * (boundaryIntegral w f b + c * gaussianPDFReal 0 1 w) +
        b * (1 - cdf (gaussianReal 0 1) (f b)) * gaussianPDFReal 0 1 b := by
  have h : -(w * (c * gaussianPDFReal 0 1 w)) ≤ perimeterGap w f b := by
    refine le_of_tendsto (tendsto_perimeterGap_nhdsLT_of_tendsto_cdf hbw hlim hi) ?_
    filter_upwards [Ico_mem_nhdsLT hbw] with x hx
    exact hmono ⟨le_rfl, hbw⟩ hx hx.1
  simp only [perimeterGap_def] at h
  linarith

/-- **Integrating the planar perimeter comparison.** Let `f` be continuously differentiable on
`(b, w)` with integrable Gaussian arc-length density there, and continuous from the right at `b`.
Let `Φ(f(x))` tend to `c` at `w`, and suppose that `perimeterGap w f` has nonpositive derivative on
`(b, w)`. Then `a φ(a)`, for the strip radius `a` at stage `b`, is at most `w` times the Gaussian
length of the graph over `(b, w)` and of the vertical side at `w`, plus `b` times the Gaussian
length of the vertical side at `b`. For a profile nonincreasing on `(b, w)`, the density is
integrable by `intervalIntegrable_boundaryIntegral_integrand_of_antitoneOn`. -/
theorem stripRadius_mul_gaussianPDFReal_le_of_deriv_perimeterGap_nonpos {w b c : ℝ} {f : ℝ → ℝ}
    (hbw : b < w) (hfb : ContinuousWithinAt f (Ici b) b)
    (hd : ∀ x ∈ Ioo b w, DifferentiableAt ℝ f x) (hdc : ∀ x ∈ Ioo b w, ContinuousAt (deriv f) x)
    (hi : IntervalIntegrable (fun t ↦ gaussianPDFReal 0 1 t * gaussianPDFReal 0 1 (f t) *
      Real.sqrt (1 + (deriv f t) ^ 2)) volume b w)
    (hlim : Tendsto (fun x ↦ cdf (gaussianReal 0 1) (f x)) (𝓝[<] w) (𝓝 c))
    (hgap : ∀ x ∈ Ioo b w, deriv (perimeterGap w f) x ≤ 0) :
    stripRadius w f b * gaussianPDFReal 0 1 (stripRadius w f b) ≤
      w * (boundaryIntegral w f b + c * gaussianPDFReal 0 1 w) +
        b * (1 - cdf (gaussianReal 0 1) (f b)) * gaussianPDFReal 0 1 b := by
  have hfc : ContinuousOn f (Ioo b w) := fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt
  have hf : AEMeasurable f (volume.restrict (uIoc b w)) := by
    rw [uIoc_of_le hbw.le, ← restrict_Ioo_eq_restrict_Ioc]
    exact hfc.aemeasurable measurableSet_Ioo
  have hdiff (x : ℝ) (hx : x ∈ Ioo b w) : DifferentiableAt ℝ (perimeterGap w f) x := by
    have hsub : uIcc x w ⊆ uIcc b w :=
      uIcc_subset_uIcc_right (Icc_subset_uIcc ⟨hx.1.le, hx.2.le⟩)
    have hfm := hfc.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo x hx
    exact (hasDerivAt_perimeterGap
      (hf.mono_set (uIoc_subset_uIoc_of_uIcc_subset_uIcc hsub)) hfm (hd x hx)
      (hasDerivAt_boundaryIntegral hfm (hd x hx).continuousAt (hdc x hx)
        (hi.mono_set hsub))).differentiableAt
  have hmono : AntitoneOn (perimeterGap w f) (Ico b w) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ico b w) (fun x hx ↦ ?_)
      (fun x hx ↦ (hdiff x (interior_Ico.subset hx)).differentiableWithinAt)
      (by simpa only [interior_Ico] using hgap)
    rcases hx.1.eq_or_lt with rfl | hbx
    · exact continuousWithinAt_perimeterGap hbw hf hfb hi
    · exact (hdiff x ⟨hbx, hx.2⟩).continuousAt.continuousWithinAt
  exact stripRadius_mul_gaussianPDFReal_le_of_antitoneOn_perimeterGap hbw hi hlim hmono

/-- **Integrating the planar perimeter comparison for a concave profile.** Let `f` be an even
concave profile on `(-w, w)` such that `Φ(f(x))` tends to `c` at `w`, and let
`p = stripRadius w f 0` be the half-width of the centered strip with the Gaussian mass of its
hypograph. If `perimeterGap w f` has nonpositive derivative at almost every point of `(0, w)`, then
`p φ(p)` is at most `w` times the Gaussian half-perimeter of the hypograph, vertical sides included.
The profile may have corners. -/
theorem stripRadius_mul_gaussianPDFReal_le_mul_boundaryIntegral_add_of_concaveOn {w c : ℝ}
    {f : ℝ → ℝ} (hw : 0 < w) (hconc : ConcaveOn ℝ (Ioo (-w) w) f)
    (heven : ∀ t ∈ Ioo (-w) w, f (-t) = f t)
    (hlim : Tendsto (fun x ↦ cdf (gaussianReal 0 1) (f x)) (𝓝[<] w) (𝓝 c))
    (hgap : ∀ᵐ x ∂volume.restrict (Ioo 0 w), deriv (perimeterGap w f) x ≤ 0) :
    stripRadius w f 0 * gaussianPDFReal 0 1 (stripRadius w f 0) ≤
      w * (boundaryIntegral w f 0 + c * gaussianPDFReal 0 1 w) := by
  have hanti := hconc.quasiconcaveOn.antitoneOn_Ico_of_even heven
  have hi := intervalIntegrable_boundaryIntegral_integrand_of_antitoneOn
    (hanti.mono (uIoo_of_le hw.le ▸ Ioo_subset_Ico_self))
  have hf : AEMeasurable f (volume.restrict (uIoc 0 w)) := by
    rw [uIoc_of_le hw.le, ← restrict_Ico_eq_restrict_Ioc]
    exact aemeasurable_restrict_of_antitoneOn measurableSet_Ico hanti
  have hmem {x : ℝ} (hx : x ∈ Ico 0 w) : x ∈ Ioo (-w) w := ⟨by linarith [hx.1], hx.2⟩
  have hmono : AntitoneOn (perimeterGap w f) (Ico 0 w) := fun a ha b hb hab ↦ by
    have hsub : uIcc a w ⊆ uIcc 0 w :=
      uIcc_subset_uIcc_right (Icc_subset_uIcc ⟨ha.1, ha.2.le⟩)
    exact perimeterGap_le_of_ae_deriv_nonpos hab hb.2.le
      (hf.mono_set (uIoc_subset_uIoc_of_uIcc_subset_uIcc hsub))
      ((hconc.locallyLipschitzOn isOpen_Ioo).locallyAbsolutelyContinuousOn
        |>.absolutelyContinuousOnInterval ordConnected_Ioo (hmem ha) (hmem hb))
      (hi.mono_set hsub)
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo ha.1 hb.2.le) hgap)
  simpa using stripRadius_mul_gaussianPDFReal_le_of_antitoneOn_perimeterGap hw hi hlim hmono

end TauCeti.Probability.GaussianPlanar
