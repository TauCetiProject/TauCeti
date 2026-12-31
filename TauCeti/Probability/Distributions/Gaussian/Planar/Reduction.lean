/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Planar.Section
public import TauCeti.Probability.Distributions.Gaussian.MinkowskiContent
import TauCeti.Analysis.Convex.Prod
import TauCeti.Probability.Distributions.Gaussian.Enlargement
import TauCeti.Probability.Distributions.Gaussian.Planar.Narrow
import TauCeti.Probability.Distributions.Gaussian.Planar.Neighborhood
import TauCeti.Probability.Distributions.Gaussian.WideStrip

/-!
# Reduction of Gaussian width–perimeter comparison to convex interpolation

Ehrhard interpolation for closed convex sets in the ambient space suffices to
compare the inradius times Gaussian perimeter with that of an equal-mass strip.
It supplies both concavity of the profile of transverse sections and the required
enlargement bounds. Passing to cylinders keeps every interpolation test in the
original space.

In the wide case, enlargement of the original set and the Gaussian half-tail
comparison suffice. In the narrow case, apply the planar comparison to the
section profile and transfer its boundary integral, including the vertical sides,
back to the original set. The perimeter is the right derivative of the mass of
closed neighborhoods at zero.

## References

* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric
  sets*, Ann. Probab. 27 (1999), 1922–1938, Theorems 2 and 3.
* A. Ehrhard, *Symétrisation dans l'espace de Gauss*, Math. Scand. 53 (1983),
  281–301, Theorem 3.2.
-/

public section

open MeasureTheory ProbabilityTheory Filter Metric Set Real
open scoped Pointwise Topology InnerProductSpace

namespace TauCeti.Probability.GaussianPlanar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {C : Set E} {ν : E} {w a d : ℝ} {f : ℝ → ℝ}

variable (hC : Convex ℝ C) (hc : IsClosed C)
  (hinterp : ∀ A B : Set E, IsClosed A → Convex ℝ A → IsClosed B → Convex ℝ B →
    ∀ u v : ℝ, cdf (gaussianReal 0 1) u ≤ (stdGaussian E).real A →
      cdf (gaussianReal 0 1) v ≤ (stdGaussian E).real B →
    ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t = 1 →
      cdf (gaussianReal 0 1) (s * u + t * v) ≤ (stdGaussian E).real (s • A + t • B))

include hC hc hinterp

private theorem concaveOn_section_profile
    (hm : ∀ t ∈ Ioo (-w) w, cdf (gaussianReal 0 1) (f t) = gaussianSectionMass ν C t) :
    ConcaveOn ℝ (Ioo (-w) w) f := by
  simp only [gaussianSectionMass_def] at hm
  let F := (ℝ ∙ ν)ᗮ
  let L : ℝ × F →ₗ[ℝ] E := (LinearMap.toSpanSingleton ℝ E ν).coprod F.subtype
  have hL := hC.linear_preimage L
  have hcl (t : ℝ) : IsClosed (Prod.mk t ⁻¹' (L ⁻¹' C)) :=
    (hc.preimage L.continuous_of_finiteDimensional).preimage (by fun_prop)
  refine ⟨convex_Ioo _ _, fun x hx y hy s t hs ht hst ↦ ?_⟩
  apply (strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le.mp
  rw [hm _ (convex_Ioo _ _ hx hy hs ht hst)]
  simp only [smul_eq_mul]
  have hxy := hL.smul_preimage_prodMk_add_smul_preimage_prodMk_subset x y hs ht hst
  exact (F.cdf_le_measureReal_stdGaussian_smul_add_smul_of_interpolation hinterp
    _ _ (hcl x) (hL.preimage_prodMk x)
    (hcl y) (hL.preimage_prodMk y) _ _ (hm x hx).le (hm y hy).le s t hs ht hst).trans
      (measureReal_mono (μ := stdGaussian F) hxy)

private theorem section_enlargement {t b : ℝ} (hb : 0 < b)
    (hm : cdf (gaussianReal 0 1) a = gaussianSectionMass ν C t) :
    ENNReal.ofReal (cdf (gaussianReal 0 1) (a + b)) ≤
      stdGaussian (ℝ ∙ ν)ᗮ (thickening b {u | t • ν + (u : E) ∈ C}) := by
  simp only [gaussianSectionMass_def] at hm
  let F := (ℝ ∙ ν)ᗮ
  let S := {u : F | t • ν + (u : E) ∈ C}
  have hS : Convex ℝ S := (hC.translate_preimage_right (t • ν)).linear_preimage F.subtype
  have hcl : IsClosed S := hc.preimage (show Continuous (fun u : F ↦ t • ν + (u : E)) by fun_prop)
  have hp : 0 < (stdGaussian F).real S := (cdf_gaussianReal_pos 0 one_ne_zero a).trans_eq hm
  obtain ⟨z, hz⟩ := nonempty_of_measureReal_ne_zero hp.ne'
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr
  refine hS.cdf_add_le_measureReal_stdGaussian_thickening_of_ball_interpolation hz ?_ hb
  intro R v hv θ hθ
  exact F.cdf_le_measureReal_stdGaussian_smul_add_smul_of_interpolation hinterp
    S _ hcl hS isClosed_closedBall (convex_closedBall z R)
    a v hm.le hv _ _ (sub_nonneg.mpr hθ.2.le) hθ.1.le (sub_add_cancel _ _)

private theorem narrow_comparison (hν : ‖ν‖ = 1) (hw : 0 < w) (hf : Measurable f)
    (he : Function.Even f)
    (hm : ∀ t ∈ Ioo (-w) w, cdf (gaussianReal 0 1) (f t) = gaussianSectionMass ν C t)
    (hmass : ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
      {z : ℝ × ℝ | z.1 ∈ Ioo (-w) w ∧ z.2 ≤ f z.1} = (stdGaussian E).real C)
    (hr : stripRadius w f 0 = a) (hn : w ^ 2 ≤ a ^ 2 + log 4)
    (hl : Tendsto (fun t ↦ cdf (gaussianReal 0 1) (f t)) (𝓝[<] w)
      (𝓝 (gaussianSectionMass ν C w)))
    (hd : Tendsto (fun h : ℝ ↦
      ((stdGaussian E).real (Metric.cthickening h C) - (stdGaussian E).real C) / h)
      (𝓝[>] 0) (𝓝 d)) :
    2 * a * gaussianPDFReal 0 1 a ≤ w * d := by
  have heven : ∀ t ∈ Ioo (-w) w, f (-t) = f t := fun t _ ↦ he t
  have hgraph := stripRadius_mul_gaussianPDFReal_le_of_sq_le hw.le
    (concaveOn_section_profile hC hc hinterp hm) heven hl (by rwa [hr])
  rw [hr] at hgraph
  have hbd := two_mul_boundaryIntegral_add_le_of_section hν hw
    ((measurableSet_Ioo.preimage (by fun_prop)).inter
      (measurableSet_le (by fun_prop) (hf.comp (by fun_prop)))) heven hl hmass
    (eventually_nhdsWithin_of_forall fun _ hb t ht ↦
      section_enlargement hC hc hinterp hb (hm t ht)) hd
  linarith only [hgraph, mul_le_mul_of_nonneg_left hbd hw.le]

private theorem wide_comparison (ha : 0 < a) (hw : 0 ≤ w) (hz : (0 : E) ∈ C)
    (hm : (stdGaussian E).real C = 2 * cdf (gaussianReal 0 1) a - 1)
    (hwide : a ^ 2 + log 4 ≤ w ^ 2)
    (hd : Tendsto (fun h : ℝ ↦
      ((stdGaussian E).real (Metric.cthickening h C) - (stdGaussian E).real C) / h)
      (𝓝[>] 0) (𝓝 d)) :
    2 * a * gaussianPDFReal 0 1 a < w * d := by
  let q := (gaussianReal 0 1).quantile (2 * cdf (gaussianReal 0 1) a - 1)
  have hq : cdf (gaussianReal 0 1) q = 2 * cdf (gaussianReal 0 1) a - 1 :=
    cdf_quantile_gaussianReal 0 one_ne_zero
      (two_mul_cdf_gaussianReal_sub_one_mem_Ioo one_ne_zero ha)
  have hlt := two_mul_mul_gaussianPDFReal_lt_mul_gaussianIsoperimetricProfile ha hw hwide
  rw [← hq, gaussianIsoperimetricProfile_cdf] at hlt
  refine hlt.trans_le (mul_le_mul_of_nonneg_left ?_ hw)
  apply le_of_tendsto_of_tendsto (hasDerivAt_cdf_gaussianReal 0 one_ne_zero q
    |>.tendsto_slope_zero_right) hd
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have hle := hC.cdf_add_le_measureReal_stdGaussian_thickening_of_ball_interpolation hz
    (a := q) (fun R v hv θ hθ ↦ hinterp _ _ hc hC isClosed_closedBall (convex_closedBall _ R)
      q v (hq.trans hm.symm).le hv _ _ (sub_nonneg.mpr hθ.2.le) hθ.1.le (sub_add_cancel _ _)) hr
  simp only [smul_eq_mul, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (sub_le_sub
    (hle.trans (measureReal_mono (thickening_subset_cthickening r C))) (hm.trans hq.symm).le) hr.le

/-- **Width–perimeter comparison from Ehrhard interpolation in the same dimension.**
Suppose Gaussian masses of closed convex sets in `E` satisfy Ehrhard's interpolation
inequality `hinterp`. For a closed symmetric convex set of the mass of a centered strip
of half-width `a > 0`, its centered inradius times the right derivative of the Gaussian
mass of its closed neighborhoods is at least `2 a φ(a)`. -/
theorem _root_.Convex.mul_gaussianPDFReal_le_infDist_mul_derivWithin_of_interpolation
    (hs : ∀ x ∈ C, -x ∈ C) (ha : 0 < a)
    (hm : (stdGaussian E).real C = 2 * cdf (gaussianReal 0 1) a - 1) :
    2 * a * gaussianPDFReal 0 1 a ≤ infDist (0 : E) Cᶜ *
      derivWithin (fun h ↦ (stdGaussian E).real (Metric.cthickening h C)) (Ici 0) 0 := by
  obtain ⟨w, ν, haw, hg, hν, _, hcases⟩ :=
    hC.exists_eq_strip_or_gaussianSectionMass_profile hc hs ha hm
  have hw := ha.trans_le haw
  have hw' := hg.unique (hC.le_infDist_compl_and_isGreatest_of_measureReal_stdGaussian_eq
    hc hs ha hm).2
  rw [← hw']
  let g := fun h ↦ (stdGaussian E).real (Metric.cthickening h C)
  have hd : HasDerivWithinAt g (derivWithin g (Ici 0) 0) (Ici 0) 0 :=
    (hC.differentiableWithinAt_measureReal_stdGaussian_cthickening hw
      (ball_subset_closedBall.trans hg.1)).hasDerivWithinAt
  have hlim : Tendsto (fun h : ℝ ↦
      ((stdGaussian E).real (Metric.cthickening h C) - (stdGaussian E).real C) / h)
      (𝓝[>] 0) (𝓝 (derivWithin g (Ici 0) 0)) := by
    simpa only [Ici_sdiff_left, slope_fun_def_field, sub_zero, g, cthickening_zero,
      hc.closure_eq] using hasDerivWithinAt_iff_tendsto_slope.mp hd
  rcases le_total (a ^ 2 + log 4) (w ^ 2) with hwide | hn
  · exact (wide_comparison hC hc hinterp ha hw.le (hg.1 (mem_closedBall_self hw.le))
      hm hwide hlim).le
  rcases hcases with ⟨_, hwa, hstrip⟩ | ⟨f, hf, he, hmatch, hmass, hr, hl⟩
  · rw [hstrip.derivWithin (uniqueDiffWithinAt_Ici _), hwa]
    exact le_of_eq (by ring)
  · exact narrow_comparison hC hc hinterp hν hw hf he hmatch hmass hr hn hl hlim

end TauCeti.Probability.GaussianPlanar
