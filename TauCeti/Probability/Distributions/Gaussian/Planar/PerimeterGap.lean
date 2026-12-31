/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Local
public import TauCeti.Probability.Distributions.Gaussian.Planar.Deformation
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.Quasiconvex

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
concavity, and no differentiability of the profile. The monotonicity follows if `perimeterGap w f`
has nonpositive derivative almost everywhere on `(b, w)`, and the profile is locally absolutely
continuous on `(b, w)` and continuous from the right at `b`
(`stripRadius_mul_gaussianPDFReal_le_of_ae_deriv_perimeterGap_nonpos`). The profile may have
corners, and nothing is assumed outside `[b, w)`.

An even concave profile on `(-w, w)` satisfies all these regularity conditions at `b = 0`. It is
locally Lipschitz, hence locally absolutely continuous, and it is nonincreasing on `[0, w)`, which
makes the density integrable even if the graph is infinitely steep at `±w`.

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

/-- If the Gaussian arc-length density of `f` is integrable on `(b, w)`, `perimeterGap w f` is
nonincreasing on `[b, w)` and `Φ(f(x))` tends to `c` at `w`, then `a φ(a)`, for the strip radius `a`
at stage `b`, is at most `w` times the graph integral over `(b, w)`, plus the endpoint terms
`w c φ(w)` and `b (1 - Φ(f(b))) φ(b)`. If `f` is moreover sufficiently regular, for instance
continuous on `[b, w)` and continuously differentiable on `(b, w)`, then the graph has finite
Gaussian length, equal to the graph integral, and the endpoint terms are `w` and `b` times the
Gaussian lengths of the vertical sides at `w` and `b`. Regularity alone does not make the length
finite, so integrability of the density is needed for this interpretation too. -/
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

/-- **Integrating the planar perimeter comparison.** Let `f` be locally absolutely continuous on
`(b, w)` with integrable Gaussian arc-length density there, and continuous from the right at `b`.
Let `Φ(f(x))` tend to `c` at `w`, and suppose that `perimeterGap w f` has nonpositive derivative at
almost every point of `(b, w)`. Then `a φ(a)`, for the strip radius `a` at stage `b`, is at most `w`
times the Gaussian length of the graph over `(b, w)` and of the vertical side at `w`, plus `b` times
the Gaussian length of the vertical side at `b`. The profile may have corners. If it is
nonincreasing on `(b, w)`, the density is integrable by
`intervalIntegrable_boundaryIntegral_integrand_of_antitoneOn`. -/
theorem stripRadius_mul_gaussianPDFReal_le_of_ae_deriv_perimeterGap_nonpos {w b c : ℝ} {f : ℝ → ℝ}
    (hbw : b < w) (hfb : ContinuousWithinAt f (Ici b) b)
    (hac : LocallyAbsolutelyContinuousOn f (Ioo b w))
    (hi : IntervalIntegrable (fun t ↦ gaussianPDFReal 0 1 t * gaussianPDFReal 0 1 (f t) *
      Real.sqrt (1 + (deriv f t) ^ 2)) volume b w)
    (hlim : Tendsto (fun x ↦ cdf (gaussianReal 0 1) (f x)) (𝓝[<] w) (𝓝 c))
    (hgap : ∀ᵐ x ∂volume.restrict (Ioo b w), deriv (perimeterGap w f) x ≤ 0) :
    stripRadius w f b * gaussianPDFReal 0 1 (stripRadius w f b) ≤
      w * (boundaryIntegral w f b + c * gaussianPDFReal 0 1 w) +
        b * (1 - cdf (gaussianReal 0 1) (f b)) * gaussianPDFReal 0 1 b := by
  have hf : AEMeasurable f (volume.restrict (uIoc b w)) := by
    rw [uIoc_of_le hbw.le, ← restrict_Ioo_eq_restrict_Ioc]
    exact (hac.continuousOn ordConnected_Ioo).aemeasurable measurableSet_Ioo
  have hmono : AntitoneOn (perimeterGap w f) (Ioo b w) := fun x hx y hy hxy ↦ by
    have hsub : uIcc x w ⊆ uIcc b w :=
      uIcc_subset_uIcc_right (Icc_subset_uIcc ⟨hx.1.le, hx.2.le⟩)
    exact perimeterGap_le_of_ae_deriv_nonpos hxy hy.2.le
      (hf.mono_set (uIoc_subset_uIoc_of_uIcc_subset_uIcc hsub))
      (hac.absolutelyContinuousOnInterval ordConnected_Ioo hx hy) (hi.mono_set hsub)
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hx.1.le hy.2.le) hgap)
  refine stripRadius_mul_gaussianPDFReal_le_of_antitoneOn_perimeterGap hbw hi hlim ?_
  rw [← insert_left_Ioo hbw]
  exact hmono.dual_right.insert_of_continuousWithinAt (left_nhdsWithin_Ioo_neBot hbw)
    ((continuousWithinAt_perimeterGap hbw hf hfb hi).mono Ioo_subset_Ico_self)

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
  have hlip := hconc.locallyLipschitzOn isOpen_Ioo
  have h0 : (0 : ℝ) ∈ Ioo (-w) w := ⟨neg_lt_zero.2 hw, hw⟩
  simpa using stripRadius_mul_gaussianPDFReal_le_of_ae_deriv_perimeterGap_nonpos hw
    (hlip.continuousOn.continuousAt (isOpen_Ioo.mem_nhds h0)).continuousWithinAt
    (hlip.locallyAbsolutelyContinuousOn.mono (Ioo_subset_Ioo_left h0.1.le))
    (intervalIntegrable_boundaryIntegral_integrand_of_antitoneOn
      (hanti.mono (uIoo_of_le hw.le ▸ Ioo_subset_Ico_self))) hlim hgap

end TauCeti.Probability.GaussianPlanar
