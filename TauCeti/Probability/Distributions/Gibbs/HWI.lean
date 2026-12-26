/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.FisherInformation.Score
public import TauCeti.Probability.Distributions.Gibbs.Talagrand
import TauCeti.InformationTheory.KullbackLeibler.FirstVariation
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.OptimalTransport.Brenier

/-!
# The HWI inequality for Gibbs laws

Otto and Villani's HWI inequality bounds relative entropy by a combination of quadratic
Wasserstein distance and relative Fisher information. We prove it for a nonnegative,
compactly supported `C²` density against a Gibbs law with finite second moment. The lower
curvature bound can have either sign, and the potential need not be smooth.

We compare the first variation of relative entropy with its displacement convexity bound
along the Brenier map to equilibrium. The squared speed of this interpolation is exactly
the squared Wasserstein distance. Cauchy–Schwarz bounds the pairing with the relative score.

## Reference

* N. Gozlan and C. Léonard, *Transport inequalities. A survey*, arXiv:1003.3852v1,
  Corollary 7.4 (the HWI inequality of F. Otto and C. Villani).
-/

public section

open Filter InformationTheory MeasureTheory Set TauCeti
open scoped ENNReal Gradient InnerProductSpace NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  {V f : E → ℝ} {κ : ℝ}

namespace TauCeti

/-- The displacement toward the Gibbs law has norm `W₂`, and the relative entropy along
it lies below the quadratic interpolant with curvature `κ`. -/
private theorem exists_displacement_to_gibbsMeasure
    (hV : StrongConvexOn univ κ V) (hm : HasFiniteMoment 2 (gibbsMeasure V))
    {ν : Measure E} [IsProbabilityMeasure ν] (hν : HasFiniteMoment 2 ν)
    (hk : klDiv ν (gibbsMeasure V) ≠ ∞) :
    ∃ v : E → E, MemLp v 2 ν ∧ eLpNorm v 2 ν = wassersteinEDist 2 ν (gibbsMeasure V) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        (klDiv (ν.map fun x ↦ x + t • v x) (gibbsMeasure V) : EReal) ≤
          ((1 - t) * (klDiv ν (gibbsMeasure V)).toReal -
            κ / 2 * t * (1 - t) * (eLpNorm v 2 ν).toReal ^ 2 : ℝ) := by
  have := isProbabilityMeasure_gibbsMeasure (integrable_exp_neg_of_klDiv_gibbsMeasure_ne_top hk)
  have hfin : transportCost (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      ν (gibbsMeasure V) ≠ ∞ := by
    simpa only [ProbabilityMeasure.coe_mk, congrArg ProbabilityMeasure.toMeasure
      (WassersteinSpace.coe_mk ⟨ν, inferInstance⟩ hν), congrArg ProbabilityMeasure.toMeasure
      (WassersteinSpace.coe_mk ⟨gibbsMeasure V, inferInstance⟩ hm)] using
      transportCost_norm_sub_sq_div_two_ne_top (WassersteinSpace.mk ⟨ν, inferInstance⟩ hν)
        (WassersteinSpace.mk ⟨gibbsMeasure V, inferInstance⟩ hm)
  have hac := (klDiv_ne_top_iff.1 hk).1.trans (gibbsMeasure_absolutelyContinuous V)
  obtain ⟨u, hu, -, hb, hd, hT, hπ, -⟩ := exists_isKantorovichOptimalTransportMap_gradient hac hfin
  let T := ∇ fun x ↦ (u x).toReal
  let v := fun x ↦ T x - x
  have hmeas : AEMeasurable T ν := hT.toHasLaw.aemeasurable
  have hv : MemLp v 2 ν :=
    (memLp_of_hasFiniteMoment_map hmeas (hT.toHasLaw.map_eq.symm ▸ hm)).sub hν.memLp_id
  have ho := isOptimalCoupling_edist_rpow_two_of_norm_sub_sq_div_two ((hπ _).2 rfl)
  have he := ((isOptimalCoupling_edist_rpow_iff measurable_edist two_ne_zero
    ENNReal.ofNat_ne_top).1 (by simpa only [ENNReal.toReal_ofNat] using ho)).2
  refine ⟨v, hv, ?_, fun t ht ↦ ?_⟩
  · rw [graphPlan_def, eLpNorm_map_measure measurable_edist.aestronglyMeasurable
      (aemeasurable_prodMk_self hmeas)] at he
    refine Eq.trans (eLpNorm_congr_eNorm_ae hv.aestronglyMeasurable (by fun_prop) ?_) he
    exact .of_forall fun x ↦ by simp [v, T, eDist_eq_eNorm_sub, eNorm_sub_rev]
  · have h := hV.klDiv_map_smul_add_smul_gradient_gibbsMeasure_le hν hm hk (by simp) hu hb
      (hd.mono fun _ hx ↦ mem_interior_iff_mem_nhds.mpr hx.1) hT.toHasLaw ht
    have cost : (∫ z, ‖z.1 - z.2‖ ^ 2 ∂graphPlan T ν) = (eLpNorm v 2 ν).toReal ^ 2 := by
      rw [integral_graphPlan hmeas (by fun_prop),
        ← integral_norm_sq_eq_toReal_eLpNorm_sq hv.aestronglyMeasurable]
      exact integral_congr_ae (.of_forall fun x ↦ by simp [v, norm_sub_rev])
    have path (x : E) : x + t • v x = (1 - t) • x + t • T x := by unfold v; module
    simp only [path, ← cost]
    simpa only [klDiv_self, ENNReal.toReal_zero, mul_zero, add_zero] using h

omit [(volume : Measure E).IsAddHaarMeasure] in
/-- Comparison of the first variation and the quadratic upper bound along the displacement. -/
private theorem klDiv_add_curvature_le_neg_integral
    {K : ℝ≥0} (hf : LipschitzSmoothWith ℝ K f) (hs : HasCompactSupport f)
    (hn : ∀ x, 0 ≤ f x) {v : E → E}
    (hv : MemLp v 2 ((gibbsMeasure V).withDensity fun x ↦ ENNReal.ofReal (f x)))
    (hu : let ν := (gibbsMeasure V).withDensity fun x ↦ ENNReal.ofReal (f x)
          ∀ t ∈ Icc (0 : ℝ) 1,
            (klDiv (ν.map fun x ↦ x + t • v x) (gibbsMeasure V) : EReal) ≤
              ((1 - t) * (klDiv ν (gibbsMeasure V)).toReal -
                κ / 2 * t * (1 - t) * (eLpNorm v 2 ν).toReal ^ 2 : ℝ)) :
    let ν := (gibbsMeasure V).withDensity fun x ↦ ENNReal.ofReal (f x)
    (klDiv ν (gibbsMeasure V)).toReal + κ / 2 * (eLpNorm v 2 ν).toReal ^ 2 ≤
      -(∫ x, ⟪∇ (fun y ↦ Real.log (f y)) x, v x⟫_ℝ ∂ν) := by
  intro ν
  let H := (klDiv ν (gibbsMeasure V)).toReal
  let W := (eLpNorm v 2 ν).toReal
  rw [← neg_le_neg_iff, neg_neg]
  by_contra! h
  obtain ⟨a, ha, ha'⟩ := exists_between h
  have ht : Tendsto (fun t : ℝ ↦ -(H + κ / 2 * (1 - t) * W ^ 2)) (𝓝[>] 0)
      (𝓝 (-(H + κ / 2 * W ^ 2))) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  -- After dividing by t, the upper bound tends to a value strictly below a.
  apply ha.not_ge
  refine ge_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hf.eventually_le_klDiv_map_add_smul hs hn hv ha']
    with t htime hlow
  have hbound := (EReal.coe_ennreal_le_coe_ennreal_iff.2 hlow).trans
    (hu t (Ioo_subset_Icc_self htime))
  rw [EReal.coe_ennreal_ofReal, EReal.coe_le_coe_iff, max_le_iff] at hbound
  apply le_of_mul_le_mul_left _ htime.1
  dsimp only [H, W, ν]
  linarith only [hbound.1]

end TauCeti

/-- **The HWI inequality** of Otto and Villani for a Gibbs law with a lower curvature bound
of either sign. For a compactly supported nonnegative `C²` probability density, the relative
entropy, Wasserstein distance and relative Fisher information are finite and satisfy
`H ≤ W √I - (κ / 2) W²`. Normalization forces the Gibbs law to be nonzero. -/
theorem StrongConvexOn.klDiv_le_hwi (hV : StrongConvexOn univ κ V)
    (hm : HasFiniteMoment 2 (gibbsMeasure V)) (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport f)
    (hn : ∀ x, 0 ≤ f x) (h₁ : ∫ x, f x ∂gibbsMeasure V = 1) :
    let μ := gibbsMeasure V
    let ν := μ.withDensity fun x ↦ ENNReal.ofReal (f x)
    klDiv ν μ ≠ ∞ ∧ wassersteinEDist 2 ν μ ≠ ∞ ∧ μ.relativeFisherInformation f ≠ ∞ ∧
      (klDiv ν μ).toReal ≤ (wassersteinEDist 2 ν μ).toReal *
        √(μ.relativeFisherInformation f).toReal - κ / 2 * (wassersteinEDist 2 ν μ).toReal ^ 2 := by
  intro μ ν
  have : IsProbabilityMeasure ν :=
    TauCeti.MeasureTheory.isProbabilityMeasure_withDensity_ofReal (.of_forall hn) h₁
  have hk : klDiv ν μ ≠ ∞ := Measure.klDiv_withDensity_ofReal_ne_top hf.continuous.aemeasurable
    ((Real.continuous_mul_log.comp hf.continuous).integrable_of_hasCompactSupport hs.mul_right)
  have hν : HasFiniteMoment 2 ν := by
    apply hasFiniteMoment_of_ae_mem_of_isBounded 0 (hs.isCompact.isBounded)
    rw [ae_withDensity_iff hf.continuous.measurable.ennreal_ofReal]
    exact .of_forall fun x hx ↦ subset_tsupport f (ENNReal.ofReal_pos.mp (pos_of_ne_zero hx)).ne'
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (hs.fderiv ℝ)
    (hf.fderiv_right (m := 1) (by norm_num)) one_ne_zero
  have hL := LipschitzSmoothWith.of_lipschitzWith_fderiv (hf.differentiable (by simp)) hK
  have hi : μ.relativeFisherInformation f ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (hL.relativeFisherInformation_le hn μ)
  obtain ⟨v, hv, he, hu⟩ := exists_displacement_to_gibbsMeasure hV hm hν hk
  refine ⟨hk, he ▸ hv.eLpNorm_ne_top, hi, ?_⟩
  rw [← he, le_sub_iff_add_le]
  refine (klDiv_add_curvature_le_neg_integral hL hs hn hv hu).trans ?_
  have hcs := ENNReal.toReal_mono
    (ENNReal.mul_ne_top hi (ENNReal.pow_ne_top hv.eLpNorm_ne_top))
    (μ.enorm_integral_inner_gradient_log_sq_le hL.differentiable v)
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow, toReal_eNorm,
    Real.norm_eq_abs] at hcs
  have h := Real.abs_le_sqrt hcs
  rw [abs_abs, Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_sq ENNReal.toReal_nonneg,
    mul_comm] at h
  exact (neg_le_abs _).trans h
