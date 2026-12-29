/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Planar.Deformation
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.ContinuousFDeriv
import TauCeti.Analysis.Convex.Quasiconvex

/-!
# From the planar deformation to the Gaussian perimeter comparison

Let `f` be an even concave profile on `(-w, w)` that is differentiable on `(0, w)`. Filling the
vertical lines over `(-x, x)`, with `x` increasing to `w`, deforms the hypograph of `f` into the
strip of half-width `w`. Write `Φ` and `φ` for the standard normal distribution function and
density, let `p = stripRadius w f 0` be the half-width of the centered strip with the Gaussian mass
of the hypograph, and let `c` be the limit of `Φ(f(x))` as `x` tends to `w`. If the boundary
comparison `perimeterGap w f` has nonpositive derivative on `(0, w)`, integrating it gives the
inequality `p φ(p) ≤ w (∫ t in 0..w, φ(t) φ(f(t)) √(1 + f'(t)²) + c φ(w))`.

The two sides are half-perimeters weighted by the half-widths `p` and `w`. The strip has Gaussian
half-perimeter `φ(p)`. For the hypograph, the integral is the contribution of the graph and `c φ(w)`
is that of the vertical sides at `±w`, which is zero exactly when the profile tends to minus
infinity there. Since `p ≤ w`, the weighted inequality is weaker than a comparison of the perimeters
themselves.

The general theorem starts from any stage `b < w` and needs neither evenness nor concavity. It
assumes that the profile is continuously differentiable on `(b, w)` and continuous from the right at
`b`, that its Gaussian arc-length density is integrable on `(b, w)`, and that `Φ(f(x))` converges at
`w`. Nothing is assumed outside `[b, w)`. A profile concave on `(-w, w)`, even, and differentiable
on `(0, w)` satisfies the regularity assumptions at `b = 0`: it is continuous, its derivative on
`(0, w)` is continuous, and monotonicity makes the density integrable even if the graph is
infinitely steep at `±w`. The profile may have a corner at zero.

## References

* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric sets*,
  Ann. Probab. 27 (1999), 1922–1938, proof of Theorem 2, pp. 1934–1935.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace TauCeti.Probability.GaussianPlanar

/-- The boundary comparison is continuous from the right at `b` if the profile is, provided that the
profile agrees on `(b, w)` with a measurable function and has an integrable Gaussian arc-length
density there. -/
private theorem continuousWithinAt_perimeterGap {w b : ℝ} {f g : ℝ → ℝ} (hg : Measurable g)
    (hbw : b < w) (hfg : EqOn f g (Ioo b w)) (hfb : ContinuousWithinAt f (Ici b) b)
    (hi : IntervalIntegrable (fun t ↦ gaussianPDFReal 0 1 t * gaussianPDFReal 0 1 (f t) *
      Real.sqrt (1 + (deriv f t) ^ 2)) volume b w) :
    ContinuousWithinAt (perimeterGap w f) (Ico b w) b := by
  have hsub {x : ℝ} (hx : x ∈ Ico b w) : EqOn f g (uIoo x w) :=
    hfg.mono (uIoo_of_le hx.2.le ▸ Ioo_subset_Ioo_left hx.1)
  have hB : ContinuousWithinAt (boundaryIntegral w f) (Ico b w) b :=
    (continuousOn_boundaryIntegral hi b left_mem_uIcc).mono
      (uIcc_of_le hbw.le ▸ Ico_subset_Icc_self)
  have hr : ContinuousWithinAt (stripRadius w f) (Ico b w) b :=
    (continuous_stripRadius w hg).continuousWithinAt.congr
      (fun x hx ↦ stripRadius_congr (hsub hx)) (stripRadius_congr (hsub ⟨le_rfl, hbw⟩))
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
  classical
  -- Only the profile on `(b, w)` matters, and there it agrees with a measurable function.
  obtain ⟨g, hg, hfg⟩ : ∃ g : ℝ → ℝ, Measurable g ∧ EqOn f g (Ioo b w) :=
    ⟨(Ioo b w).piecewise f 0, ContinuousOn.measurable_piecewise
      (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt) continuousOn_const measurableSet_Ioo,
      (piecewise_eqOn _ _ _).symm⟩
  have hdiff (x : ℝ) (hx : x ∈ Ioo b w) : DifferentiableAt ℝ (perimeterGap w f) x := by
    have hev : f =ᶠ[𝓝 x] g := hfg.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2)
    have hgi : IntervalIntegrable (fun t ↦ gaussianPDFReal 0 1 t * gaussianPDFReal 0 1 (g t) *
        Real.sqrt (1 + (deriv g t) ^ 2)) volume x w := by
      refine (hi.congr_uIoo fun t ht ↦ ?_).mono_set (uIcc_subset_uIcc_right (Icc_subset_uIcc
        ⟨hx.1.le, hx.2.le⟩))
      rw [uIoo_of_le hbw.le] at ht
      simp only [hfg ht, hfg.deriv isOpen_Ioo ht]
    have hgx := (hd x hx).congr_of_eventuallyEq hev.symm
    have hB := hasDerivAt_boundaryIntegral hg hgx.continuousAt ((hdc x hx).congr hev.deriv) hgi
    refine (hasDerivAt_perimeterGap hg hgx hB).differentiableAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact perimeterGap_congr (hfg hy)
      (hfg.mono (uIoo_of_le hy.2.le ▸ Ioo_subset_Ioo_left hy.1.le))
  have hmono : AntitoneOn (perimeterGap w f) (Ico b w) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ico b w) (fun x hx ↦ ?_)
      (fun x hx ↦ (hdiff x (interior_Ico.subset hx)).differentiableWithinAt)
      (by simpa only [interior_Ico] using hgap)
    rcases hx.1.eq_or_lt with rfl | hbx
    · exact continuousWithinAt_perimeterGap hg hbw hfg hfb hi
    · exact (hdiff x ⟨hbx, hx.2⟩).continuousAt.continuousWithinAt
  exact stripRadius_mul_gaussianPDFReal_le_of_antitoneOn_perimeterGap hbw hi hlim hmono

/-- **Integrating the planar perimeter comparison for a concave profile.** Let `f` be an even
concave profile on `(-w, w)`, differentiable on `(0, w)`, such that `Φ(f(x))` tends to `c` at `w`,
and let `p = stripRadius w f 0` be the half-width of the centered strip with the Gaussian mass of
its hypograph. If `perimeterGap w f` has nonpositive derivative on `(0, w)`, then `p φ(p)` is at
most `w` times the Gaussian half-perimeter of the hypograph, vertical sides included. -/
theorem stripRadius_mul_gaussianPDFReal_le_mul_boundaryIntegral_add_of_concaveOn {w c : ℝ}
    {f : ℝ → ℝ} (hw : 0 < w) (hconc : ConcaveOn ℝ (Ioo (-w) w) f)
    (heven : ∀ t ∈ Ioo (-w) w, f (-t) = f t) (hd : DifferentiableOn ℝ f (Ioo 0 w))
    (hlim : Tendsto (fun x ↦ cdf (gaussianReal 0 1) (f x)) (𝓝[<] w) (𝓝 c))
    (hgap : ∀ x ∈ Ioo 0 w, deriv (perimeterGap w f) x ≤ 0) :
    stripRadius w f 0 * gaussianPDFReal 0 1 (stripRadius w f 0) ≤
      w * (boundaryIntegral w f 0 + c * gaussianPDFReal 0 1 w) := by
  have hanti : AntitoneOn f (Ioo 0 w) :=
    (hconc.quasiconcaveOn.antitoneOn_of_even (fun t ht ↦ ⟨neg_lt_neg ht.2, neg_lt.1 ht.1⟩)
      heven).mono fun t ht ↦ ⟨⟨by linarith [ht.1], ht.2⟩, ht.1.le⟩
  have hf0 : ContinuousAt f 0 :=
    (hconc.continuousOn isOpen_Ioo).continuousAt (Ioo_mem_nhds (neg_lt_zero.2 hw) hw)
  have hdc (x : ℝ) (hx : x ∈ Ioo 0 w) : ContinuousAt (deriv f) x := by
    have hconc' := hconc.subset (Ioo_subset_Ioo_left (neg_nonpos.2 hw.le)) (convex_Ioo 0 w)
    have h := (hconc'.neg.continuousOn_fderiv isOpen_Ioo hd.neg).continuousAt
      (isOpen_Ioo.mem_nhds hx)
    simpa [Function.comp_def, fderiv_neg] using
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.continuousAt.comp h).neg
  simpa using stripRadius_mul_gaussianPDFReal_le_of_deriv_perimeterGap_nonpos hw
    hf0.continuousWithinAt (fun x hx ↦ hd.differentiableAt (isOpen_Ioo.mem_nhds hx)) hdc
    (intervalIntegrable_boundaryIntegral_integrand_of_antitoneOn (uIoo_of_le hw.le ▸ hanti))
    hlim hgap

end TauCeti.Probability.GaussianPlanar
