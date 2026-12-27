/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Planar.Deformation
public import Mathlib.Analysis.Convex.Function
import TauCeti.Analysis.Calculus.IntervalIntegral.SymmetricAverage
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.Order.ProjIcc

/-!
# Approximation of concave profiles for Gaussian perimeter comparison

An even concave graph on an open interval may have corners, unbounded slopes and
vertical sides at its ends. The planar comparison with a strip uses four quantities:
the half-width, the equal-mass strip radius, the Gaussian graph integral on the right
half, and the limiting vertical Gaussian mass at the right endpoint. The last mass
multiplied by the Gaussian density at the endpoint accounts for one vertical side.

`exists_tendsto_stripRadius_boundaryIntegral` approximates all four quantities
simultaneously by those of differentiable even concave profiles. First truncate the
interval, then take symmetric averages on the shorter interval. On compact subintervals
local Lipschitz bounds control the Gaussian arc length under averaging. Taking the
limits in this order avoids any slope bound at the original endpoints.

## References

* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric
  sets*, Ann. Probab. 27 (1999), 1922–1938, Theorem 2 and its use in Theorem 3.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology

namespace TauCeti.Probability.GaussianPlanar

variable {w v c : ℝ} {f : ℝ → ℝ}

private noncomputable def regularData (w : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {z | ∃ (v : ℝ) (g : ℝ → ℝ), v ∈ Ioo 0 w ∧ Continuous g ∧
    ConcaveOn ℝ (Icc (-v) v) g ∧ (∀ t ∈ Icc (-v) v, g (-t) = g t) ∧
    DifferentiableOn ℝ g (Ioo (-v) v) ∧
    z = (v, stripRadius v g 0, boundaryIntegral v g 0, cdf (gaussianReal 0 1) (g v))}

-- Extend the truncated graph constantly on both sides. The choice of extension has
-- no effect on the integrals, since the slope only matters on the open interval.
private theorem mem_regularData (hv : v ∈ Ioo 0 w) (hc : ContinuousOn f (Icc (-v) v))
    (hf : ConcaveOn ℝ (Icc (-v) v) f) (he : ∀ t ∈ Icc (-v) v, f (-t) = f t)
    (hd : DifferentiableOn ℝ f (Ioo (-v) v)) :
    (v, stripRadius v f 0, boundaryIntegral v f 0, cdf (gaussianReal 0 1) (f v)) ∈
      regularData w := by
  have h := neg_le_self hv.1.le
  let g := IccExtend h (fun t ↦ f t)
  have hg : EqOn g f (Icc (-v) v) := fun _ ht ↦ IccExtend_of_mem h _ ht
  have hloc (t) (ht : t ∈ Ioo (-v) v) : g =ᶠ[𝓝 t] f :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) fun _ hy ↦ hg (Ioo_subset_Icc_self hy)
  refine ⟨v, g, hv, continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_domRestrict.mp hc),
    hf.congr hg.symm, ?_, hd.congr (hg.mono Ioo_subset_Icc_self), ?_⟩
  · intro t ht
    rw [hg ht, hg (by constructor <;> linarith [ht.1, ht.2] : -t ∈ Icc (-v) v), he t ht]
  · have hsub : Ioo 0 v ⊆ Ioo (-v) v := Ioo_subset_Ioo_left (neg_nonpos.mpr hv.1.le)
    have hrad : stripRadius v f 0 = stripRadius v g 0 := by
      simp only [stripRadius_def, stripLevel_def]
      apply congrArg (gaussianReal 0 1).quantile
      apply congrArg (cdf (gaussianReal 0 1) 0 + ·)
      exact intervalIntegral.integral_congr_Ioo_of_le hv.1.le fun t ht ↦ by
        rw [hg (Ioo_subset_Icc_self (hsub ht))]
    have hbd : boundaryIntegral v f 0 = boundaryIntegral v g 0 := by
      rw [boundaryIntegral_def, boundaryIntegral_def]
      exact intervalIntegral.integral_congr_Ioo_of_le hv.1.le fun t ht ↦ by
        rw [hg (Ioo_subset_Icc_self (hsub ht)), (hloc t (hsub ht)).deriv_eq]
    rw [hrad, hbd, hg (right_mem_Icc.mpr h)]

private theorem mem_closure_regularData_of_lt (hv : v ∈ Ioo 0 w)
    (hf : ConcaveOn ℝ (Ioo (-w) w) f) (he : ∀ t ∈ Ioo (-w) w, f (-t) = f t) :
    (v, stripRadius v f 0, boundaryIntegral v f 0, cdf (gaussianReal 0 1) (f v)) ∈
      closure (regularData w) := by
  have hsub : Icc 0 v ⊆ Ioo (-w) w :=
    Icc_subset_Ioo (neg_lt_zero.mpr (hv.1.trans hv.2)) hv.2
  have hL := hf.locallyLipschitzOn isOpen_Ioo
  have hΦ := (lipschitzWith_cdf_gaussianReal 0 one_ne_zero).continuous
  have hφ := (lipschitzWith_gaussianPDFReal 0 1).continuous
  have hr : Tendsto (fun r ↦ stripRadius v (symmetricAverage f r) 0) (𝓝[>] 0)
      (𝓝 (stripRadius v f 0)) := by
    have hl := hL.tendsto_integral_symmetricAverage_deriv isOpen_Ioo isCompact_Icc hsub
      ((hΦ.comp continuous_snd.fst).mul (hφ.comp continuous_fst) :
        Continuous fun p : ℝ × ℝ × ℝ ↦ cdf (gaussianReal 0 1) p.2.1 * gaussianPDFReal 0 1 p.1)
    simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hv.1.le] at hl
    simp only [stripRadius_def]
    apply (hasDerivAt_quantile_gaussianReal 0 1
      (stripLevel_mem_Ioo v f 0)).continuousAt.tendsto.comp
    simpa only [stripLevel_def, Pi.mul_apply, Function.comp_apply] using
      hl.const_add (cdf (gaussianReal 0 1) 0)
  have hb : Tendsto (fun r ↦ boundaryIntegral v (symmetricAverage f r) 0) (𝓝[>] 0)
      (𝓝 (boundaryIntegral v f 0)) := by
    have hF : Continuous fun p : ℝ × ℝ × ℝ ↦ gaussianPDFReal 0 1 p.1 *
        gaussianPDFReal 0 1 p.2.1 * Real.sqrt (1 + p.2.2 ^ 2) :=
      ((hφ.comp continuous_fst).mul (hφ.comp continuous_snd.fst)).mul
        (Real.continuous_sqrt.comp (continuous_const.add (continuous_snd.snd.pow 2)))
    simpa only [boundaryIntegral_def, intervalIntegral.integral_of_le hv.1.le,
      integral_Icc_eq_integral_Ioc] using
      hL.tendsto_integral_symmetricAverage_deriv isOpen_Ioo isCompact_Icc hsub hF
  have hc := (hΦ.tendsto (f v)).comp ((tendsto_symmetricAverage isOpen_Ioo hL.continuousOn
    (hsub (right_mem_Icc.mpr hv.1.le))).mono_left (nhdsGT_le_nhdsNE 0))
  apply mem_closure_of_tendsto (tendsto_const_nhds.prodMk_nhds
    (hr.prodMk_nhds (hb.prodMk_nhds hc)))
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr hv.2))] with r (hr : 0 < r)
      (hrv : r < w - v)
  have hw (x) (hx : x ∈ Icc (-v) v) : uIcc (x - r) (x + r) ⊆ Ioo (-w) w := by
    rw [uIcc_of_le (by linarith)]
    exact Icc_subset_Ioo (by linarith [hx.1]) (by linarith [hx.2])
  have hd (x) (hx : x ∈ Icc (-v) v) :=
    (hasDerivAt_symmetricAverage isOpen_Ioo hL.continuousOn (hw x hx)).differentiableAt
  refine mem_regularData hv (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (hf.symmetricAverage (convex_Icc _ _) hr.le ?_)
    (fun x hx ↦ symmetricAverage_neg_of_even fun t ht ↦ he t (hw x hx ht))
    (fun x hx ↦ (hd x (Ioo_subset_Icc_self hx)).differentiableWithinAt)
  intro x hx t ht
  constructor <;> linarith [hx.1, hx.2, ht.1, ht.2]

-- Truncating first retains the full limiting arc length even for unbounded endpoint slopes.
private theorem mem_closure_regularData (hw : 0 < w) (hf : ConcaveOn ℝ (Ioo (-w) w) f)
    (he : ∀ t ∈ Ioo (-w) w, f (-t) = f t)
    (hi : IntervalIntegrable (fun t ↦ gaussianPDFReal 0 1 t * gaussianPDFReal 0 1 (f t) *
      Real.sqrt (1 + (deriv f t) ^ 2)) volume 0 w)
    (hc : Tendsto (fun t ↦ cdf (gaussianReal 0 1) (f t)) (𝓝[<] w) (𝓝 c)) :
    (w, stripRadius w f 0, boundaryIntegral w f 0, c) ∈ closure (regularData w) := by
  have ht {F : ℝ → ℝ} (h : IntervalIntegrable F volume 0 w) :
      Tendsto (fun v ↦ ∫ t in (0 : ℝ)..v, F t) (𝓝[<] w) (𝓝 (∫ t in (0 : ℝ)..w, F t)) := by
    have H := (intervalIntegral.continuousOn_primitive_interval
      ((intervalIntegrable_iff').mp h)).continuousWithinAt (x := w) right_mem_uIcc
    rw [ContinuousWithinAt, uIcc_of_le hw.le, nhdsWithin_Icc_eq_nhdsLE hw] at H
    exact H.mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)
  have hmass : IntervalIntegrable
      (fun t ↦ cdf (gaussianReal 0 1) (f t) * gaussianPDFReal 0 1 t) volume 0 w := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hw.le]
    have hcont := (hf.continuousOn isOpen_Ioo).mono (Ioo_subset_Ioo_left (neg_nonpos.mpr hw.le))
    have hΦ := (lipschitzWith_cdf_gaussianReal 0 one_ne_zero).continuous.comp_continuousOn hcont
    refine (integrable_gaussianPDFReal 0 1).integrableOn.bdd_mul
      (hΦ.aestronglyMeasurable measurableSet_Ioo) (c := 1) ?_
    exact ae_of_all _ fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg _ _)]
      exact cdf_le_one _ _
  have hr : Tendsto (fun v ↦ stripRadius v f 0) (𝓝[<] w) (𝓝 (stripRadius w f 0)) := by
    simp only [stripRadius_def]
    apply (hasDerivAt_quantile_gaussianReal 0 1
      (stripLevel_mem_Ioo w f 0)).continuousAt.tendsto.comp
    simpa only [stripLevel_def] using (ht hmass).const_add (cdf (gaussianReal 0 1) 0)
  have hb : Tendsto (fun v ↦ boundaryIntegral v f 0) (𝓝[<] w) (𝓝 (boundaryIntegral w f 0)) := by
    simpa only [boundaryIntegral_def] using ht hi
  have hv : Tendsto (fun v ↦ v) (𝓝[<] w) (𝓝 w) := nhdsWithin_le_nhds
  apply isClosed_closure.mem_of_tendsto (hv.prodMk_nhds (hr.prodMk_nhds (hb.prodMk_nhds hc)))
  filter_upwards [Ioo_mem_nhdsLT hw] with v hv
  exact mem_closure_regularData_of_lt hv hf he

/-- An even concave profile with finite Gaussian graph integral is approximable by
continuous profiles differentiable on the interiors of strictly shorter intervals.
Half-width, equal-mass strip radius, half-graph integral and vertical side mass converge
simultaneously. The endpoint datum `c` is the limiting Gaussian CDF, so the result
includes both finite terminal heights and profiles tending to minus infinity. -/
theorem exists_tendsto_stripRadius_boundaryIntegral (hw : 0 < w)
    (hf : ConcaveOn ℝ (Ioo (-w) w) f) (he : ∀ t ∈ Ioo (-w) w, f (-t) = f t)
    (hi : IntervalIntegrable (fun t ↦ gaussianPDFReal 0 1 t * gaussianPDFReal 0 1 (f t) *
      Real.sqrt (1 + (deriv f t) ^ 2)) volume 0 w)
    (hc : Tendsto (fun t ↦ cdf (gaussianReal 0 1) (f t)) (𝓝[<] w) (𝓝 c)) :
    ∃ (v : ℕ → ℝ) (g : ℕ → ℝ → ℝ),
      (∀ n, v n ∈ Ioo 0 w ∧ Continuous (g n) ∧ ConcaveOn ℝ (Icc (-v n) (v n)) (g n) ∧
        (∀ t ∈ Icc (-v n) (v n), g n (-t) = g n t) ∧ DifferentiableOn ℝ (g n) (Ioo (-v n) (v n))) ∧
      Tendsto v atTop (𝓝 w) ∧
      Tendsto (fun n ↦ stripRadius (v n) (g n) 0) atTop (𝓝 (stripRadius w f 0)) ∧
      Tendsto (fun n ↦ boundaryIntegral (v n) (g n) 0) atTop (𝓝 (boundaryIntegral w f 0)) ∧
      Tendsto (fun n ↦ cdf (gaussianReal 0 1) (g n (v n))) atTop (𝓝 c) := by
  obtain ⟨z, hz, hlim⟩ := mem_closure_iff_seq_limit.mp (mem_closure_regularData hw hf he hi hc)
  simp only [regularData, mem_ofPred_eq] at hz
  choose v g hv hcont hconc heven hd heq using hz
  rw [funext heq] at hlim
  exact ⟨v, g, fun n ↦ ⟨hv n, hcont n, hconc n, heven n, hd n⟩, hlim.fst_nhds,
    hlim.snd_nhds.fst_nhds, hlim.snd_nhds.snd_nhds.fst_nhds, hlim.snd_nhds.snd_nhds.snd_nhds⟩

end TauCeti.Probability.GaussianPlanar
