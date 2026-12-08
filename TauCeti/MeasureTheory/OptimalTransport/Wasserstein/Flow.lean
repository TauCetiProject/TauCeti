/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Interval
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import TauCeti.Topology.Order.ProjIcc

/-!
# Sampling error for flows

Two flows started from the same law can be coupled by using the same initial point. If the
second field is uniformly Lipschitz in space, the Wasserstein distance between the transported
laws is bounded by the time integral of the field error along the first flow, with the
exponential weight from Grönwall's inequality. Only the second field needs to be Lipschitz.

`TauCeti.IsFlowOn.eLpNorm_dist_le_lintegral` gives the corresponding bound for the distance
between paired trajectories. `TauCeti.wassersteinEDist_map_flow_le` states the bound in terms
of the field error under the transported law. All bounds take values in `ℝ≥0∞`, so no moment
or error-integrability assumption is needed.

The proof combines `TauCeti.IsFlowOn.dist_le_integral`, the coupling induced by the two time
maps, and Minkowski's integral inequality `TauCeti.eLpNorm_integral_le_lintegral_eLpNorm_of_ne_top`.
-/

public section

open Function MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {u w φ ψ : ℝ → E → E} {a b : ℝ} {K : ℝ≥0} {p : ℝ≥0∞}
  {μ : Measure E} [SFinite μ]

/-- The `Lᵖ` distance between trajectories started at the same point is bounded by the time
integral of the `Lᵖ` field error along the first flow, weighted by `exp (K (b - t))`.
The first field is jointly continuous on the time interval; only the second needs a spatial
Lipschitz bound. The initial measure may be s-finite, and both sides may be infinite. -/
theorem IsFlowOn.eLpNorm_dist_le_lintegral (hφ : IsFlowOn u φ a b) (hψ : IsFlowOn w ψ a b)
    (hu : ContinuousOn (uncurry u) (Icc a b ×ˢ univ))
    (hw : ∀ x, ContinuousOn (w · x) (Icc a b))
    (hLip : ∀ t ∈ Icc a b, LipschitzWith K (w t)) (hφm : Measurable (uncurry φ))
    (hab : a ≤ b) (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    eLpNorm (fun x ↦ dist (φ b x) (ψ b x)) p μ ≤
      ∫⁻ t in Ioo a b, ENNReal.ofReal (Real.exp (K * (b - t))) *
        eLpNorm (fun x ↦ u t (φ t x) - w t (φ t x)) p μ := by
  -- Clamp time to the interval to obtain globally measurable extensions of both fields.
  obtain ⟨c, hc, hmem, hfix⟩ := exists_continuous_retraction_Icc hab
  have hwc : ContinuousOn (uncurry w) (Icc a b ×ˢ univ) :=
    continuousOn_prod_of_continuousOn_lipschitzOnWith' (uncurry w) K
      (fun t ht ↦ (hLip t ht).lipschitzOnWith) fun x _ ↦ hw x
  have huc : Continuous (fun q : ℝ × E ↦ u (c q.1) q.2) :=
    hu.comp_continuous ((hc.comp continuous_fst).prodMk continuous_snd)
      fun q ↦ ⟨hmem q.1, mem_univ _⟩
  have hwc' : Continuous (fun q : ℝ × E ↦ w (c q.1) q.2) :=
    hwc.comp_continuous ((hc.comp continuous_fst).prodMk continuous_snd)
      fun q ↦ ⟨hmem q.1, mem_univ _⟩
  let F : E → ℝ → ℝ := fun x t ↦
    Real.exp (K * (b - t)) * ‖u (c t) (φ t x) - w (c t) (φ t x)‖
  have hF : Measurable (uncurry F) := by
    exact (by fun_prop : Measurable fun q : E × ℝ ↦ Real.exp (K * (b - q.2))).mul
      ((huc.measurable.comp (measurable_snd.prodMk (hφm.comp measurable_swap))).sub
        (hwc'.measurable.comp (measurable_snd.prodMk (hφm.comp measurable_swap)))).norm
  have hφb : Measurable (φ b) := hφm.comp (measurable_const.prodMk measurable_id)
  have hψb := (hψ.lipschitzWith hLip (right_mem_Icc.mpr hab)).continuous.measurable
  calc eLpNorm (fun x ↦ dist (φ b x) (ψ b x)) p μ
      ≤ eLpNorm (fun x ↦ ∫ t in Ioo a b, F x t) p μ := by
        refine eLpNorm_mono_ae (hφb.dist hψb).aestronglyMeasurable (.of_forall fun x ↦ ?_)
        rw [Real.norm_of_nonneg dist_nonneg]
        refine (hφ.dist_le_integral hψ hw hLip
          (hu.comp (continuousOn_id.prodMk (hφ.isIntegralCurveOn x).continuousOn)
            fun t ht ↦ ⟨ht, mem_univ _⟩) (right_mem_Icc.mpr hab)).trans ?_
        rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
        have heq : (∫ t in Ioo a b, Real.exp (K * (b - t)) *
            ‖u t (φ t x) - w t (φ t x)‖) = ∫ t in Ioo a b, F x t :=
          setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
            simp only [F, hfix (Ioo_subset_Icc_self ht)]
        rw [heq]
        exact Real.le_norm_self _
    _ ≤ ∫⁻ t in Ioo a b, eLpNorm (fun x ↦ F x t) p μ :=
        eLpNorm_integral_le_lintegral_eLpNorm_of_ne_top hF.aestronglyMeasurable hp hp_top
    _ = _ := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        have hut : Continuous (u t) := hu.comp_continuous
          (continuous_const.prodMk continuous_id) fun _ ↦ ⟨Ioo_subset_Icc_self ht, mem_univ _⟩
        have hwt := (hLip t (Ioo_subset_Icc_self ht)).continuous
        have hφt : Measurable (φ t) := hφm.comp (measurable_const.prodMk measurable_id)
        have htm : Measurable (fun x ↦ u t (φ t x) - w t (φ t x)) := by fun_prop
        simpa only [F, hfix (Ioo_subset_Icc_self ht), Pi.smul_def, smul_eq_mul,
          Real.eNorm_of_nonneg (Real.exp_nonneg _), eLpNorm_norm _ htm.aestronglyMeasurable]
          using eLpNorm_const_smul (Real.exp (K * (b - t)))
            (fun x ↦ ‖u t (φ t x) - w t (φ t x)‖) p μ

/-- **Wasserstein sampling error.** If `φ` and `ψ` are flows of `u` and `w` on `[a, b]`, `u` is
jointly continuous there, `φ` is jointly measurable, and `w` is continuous in time and
`K`-Lipschitz in space, then their pushforwards of the same initial measure differ by at most
the exponentially weighted time integral of the `Lᵖ` field error under the laws `μ.map (φ t)`.
This holds for every s-finite initial measure and `1 ≤ p < ∞`, without moment assumptions. -/
theorem wassersteinEDist_map_flow_le (hφ : IsFlowOn u φ a b) (hψ : IsFlowOn w ψ a b)
    (hu : ContinuousOn (uncurry u) (Icc a b ×ˢ univ))
    (hw : ∀ x, ContinuousOn (w · x) (Icc a b))
    (hLip : ∀ t ∈ Icc a b, LipschitzWith K (w t)) (hφm : Measurable (uncurry φ))
    (hab : a ≤ b) (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    wassersteinEDist p (μ.map (φ b)) (μ.map (ψ b)) ≤
      ∫⁻ t in Ioo a b, ENNReal.ofReal (Real.exp (K * (b - t))) *
        (∫⁻ x, ‖u t x - w t x‖ₑ ^ p.toReal ∂(μ.map (φ t))) ^ (1 / p.toReal) := by
  have hφb : Measurable (φ b) := hφm.comp (measurable_const.prodMk measurable_id)
  have hψb := (hψ.lipschitzWith hLip (right_mem_Icc.mpr hab)).continuous.measurable
  calc wassersteinEDist p (μ.map (φ b)) (μ.map (ψ b))
      ≤ eLpNorm (fun z : E × E ↦ edist z.1 z.2) p
          (μ.map fun x ↦ (φ b x, ψ b x)) :=
        wassersteinEDist_le (isCoupling_map_prodMk_of_measurePreserving
          ⟨hφb, rfl⟩ ⟨hψb, rfl⟩) p
    _ = eLpNorm (fun x ↦ dist (φ b x) (ψ b x)) p μ := by
        rw [eLpNorm_map_measure measurable_edist.aestronglyMeasurable
          (hφb.prodMk hψb).aemeasurable]
        exact eLpNorm_congr_eNorm_ae (hφb.edist hψb).aestronglyMeasurable
          (hφb.dist hψb).aestronglyMeasurable (.of_forall fun x ↦ by
            simp [edist_dist, Real.eNorm_of_nonneg dist_nonneg])
    _ ≤ _ := (hφ.eLpNorm_dist_le_lintegral hψ hu hw hLip hφm hab hp hp_top).trans_eq (by
        refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        have hut : Continuous (u t) := hu.comp_continuous
          (continuous_const.prodMk continuous_id) fun _ ↦ ⟨Ioo_subset_Icc_self ht, mem_univ _⟩
        have hwt := (hLip t (Ioo_subset_Icc_self ht)).continuous
        have heq := eLpNorm_map_measure (g := fun x ↦ u t x - w t x) (f := φ t)
          (p := p) (μ := μ) (hut.sub hwt).measurable.aestronglyMeasurable
          (hφm.comp (measurable_const.prodMk measurable_id)).aemeasurable
        simp only [Function.comp_def] at heq
        rw [← heq,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (f := fun x ↦ u t x - w t x)
            (zero_lt_one.trans_le hp).ne' hp_top (by fun_prop)])

end TauCeti
