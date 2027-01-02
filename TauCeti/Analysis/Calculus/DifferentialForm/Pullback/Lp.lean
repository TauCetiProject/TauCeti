/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DifferentialForm.Pullback.Covector
public import TauCeti.Analysis.Calculus.FDeriv.Measurable
public import TauCeti.MeasureTheory.Function.Lp.Precomposition
public import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Normed.Module.Alternating.Basic
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.WeightedPrecomposition
import TauCeti.Topology.EMetricSpace.Lipschitz

/-!
# Pullback of Lᵖ covector fields

A bound on the derivative controls the pointwise operator on covectors. A bound on the
pushforward measure controls precomposition. Together they give `TauCeti.pullbackFormL`
via `MeasureTheory.Lp.exists_weightedComp`. We also prove convergence for uniformly
Lipschitz approximations whose derivatives converge almost everywhere. For a bi-Lipschitz
chart, pullback by the inverse cancels pullback on all Lᵖ classes. This gives the
continuous linear equivalence `OpenPartialHomeomorph.lpFormEquiv`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace Module
open scoped NNReal Topology ENNReal

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {U : Opens E} {f : E → F} {k : ℕ} {K : ℝ≥0}
  {u : F → Covector F k}

private theorem continuous_pullback_eval :
    Continuous (fun p : Covector F k × (E →L[ℝ] F) ↦
      Covector.toCovector (p.1.ofCovector.compContinuousLinearMap p.2)) := by
  simpa only [Function.comp_def, Covector.ofCovectorL_apply, Covector.ofCovectorL_symm_apply]
    using (Covector.ofCovectorL E k).symm.continuous.comp
      (((Covector.ofCovectorL F k).continuous.comp continuous_fst).compContinuousLinearMap
        continuous_snd)

variable [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E}

/-- Measurability of the pullback only requires measurability of the composed field. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.pullbackForm
    (hu : AEStronglyMeasurable (u ∘ f) μ) :
    AEStronglyMeasurable (pullbackForm f u) μ := by
  borelize (E →L[ℝ] F)
  refine (continuous_pullback_eval.comp_aestronglyMeasurable
    (hu.prodMk (measurable_fderiv ℝ f).aestronglyMeasurable)).congr ?_
  exact .of_forall fun x ↦ (pullbackForm_apply f u x).symm

/-- Uniformly Lipschitz approximations with almost everywhere convergent derivatives
give convergence of the pullbacks of continuous fields on a common compact range.
The Lipschitz and range bounds need only hold eventually. -/
theorem tendsto_eLpNorm_sub_pullbackForm {p : ℝ≥0∞} (hp : p ≠ ⊤) {g : ℕ → E → F} {s : Set F}
    [IsFiniteMeasure (μ.restrict U)] (hs : IsCompact s) (hu : ContinuousOn u s)
    (hg : ∀ᶠ n in atTop, LipschitzOnWith K (g n) U) (hm : ∀ᶠ n in atTop, MapsTo (g n) U s)
    (ht : ∀ᵐ x ∂μ.restrict U, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x)))
    (hd : ∀ᵐ x ∂μ.restrict U, Tendsto (fun n ↦ fderiv ℝ (g n) x) atTop (𝓝 (fderiv ℝ f x))) :
    Tendsto (fun n ↦ eLpNorm (pullbackForm (g n) u - pullbackForm f u) p (μ.restrict U))
      atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuousOn hu
  refine tendsto_eLpNorm_sub_of_ae_tendsto_of_eNorm_le hp ?_
    (memLp_const (√((finrank ℝ E).choose k) * (K : ℝ) ^ k * B)).eNorm ?_ ?_
  · filter_upwards [hg, hm] with n hgn hmn
    exact ((hu.comp hgn.continuousOn hmn).aestronglyMeasurable
      U.isOpen.measurableSet).pullbackForm
  · filter_upwards [hg, hm] with n hgn hmn
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
    have hdg := norm_fderiv_le_of_lipschitzOn ℝ (U.isOpen.mem_nhds hx) hgn
    exact eNorm_le_iff_norm_le.2 (((norm_pullbackForm_le hdg u).trans
      (mul_le_mul_of_nonneg_left (hB _ (hmn hx)) (by positivity))).trans (Real.le_norm_self _))
  filter_upwards [hd, ht, ae_restrict_mem U.isOpen.measurableSet] with x hx hxg hxU
  have hmem := hm.mono fun _ hn ↦ hn hxU
  have hxs := hs.isClosed.mem_of_tendsto hxg hmem
  simp only [pullbackForm_apply]
  exact continuous_pullback_eval.continuousAt.tendsto.comp
    (((hu _ hxs).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hxg hmem)).prodMk_nhds hx)

variable [MeasurableSpace F] {ν : Measure F} {C p : ℝ≥0∞}

/-- The pullback estimate for a map with bounded derivative and dominated pushforward.
The binomial factor comes from comparing the two norms on the source covectors. -/
theorem eLpNorm_pullbackForm_le (hf : AEMeasurable f μ) (hmap : μ.map f ≤ C • ν)
    (hd : ∀ᵐ x ∂μ, ‖fderiv ℝ f x‖ ≤ K) (p : ℝ≥0∞) :
    eLpNorm (pullbackForm f u) p μ ≤
      ENNReal.ofReal (√((finrank ℝ E).choose k) * (K : ℝ) ^ k) *
        (C ^ (1 / p).toReal * eLpNorm u p ν) := by
  let B := √((finrank ℝ E).choose k) * (K : ℝ) ^ k
  have hb : ∀ᵐ x ∂μ, ‖pullbackForm f u x‖ ≤ B * ‖(u ∘ f) x‖ :=
    hd.mono fun _ hx ↦ norm_pullbackForm_le hx u
  refine le_trans ?_ (mul_le_mul_right (eLpNorm_comp_le_of_map_le_smul (g := u) hf hmap p) _)
  by_cases h : AEStronglyMeasurable (u ∘ f) μ
  · exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul h.pullbackForm hb p
  rw [eLpNorm_of_not_aestronglyMeasurable h]
  by_cases hB : B = 0
  · have hz : pullbackForm f u =ᵐ[μ] 0 := by
      filter_upwards [hb] with x hx
      simpa [hB] using hx
    rw [eLpNorm_eq_zero_of_ae_zero hz]
    exact bot_le
  rw [ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr
    (lt_of_le_of_ne (by positivity : 0 ≤ B) (Ne.symm hB)))]
  exact le_top

/-- Pullback preserves membership in every Lᵖ space, including the essential supremum
endpoint, for maps with bounded derivative and dominated pushforward. -/
theorem _root_.MeasureTheory.MemLp.pullbackForm (hu : MemLp u p ν)
    (hf : AEMeasurable f μ) (hC : C ≠ ⊤) (hmap : μ.map f ≤ C • ν)
    (hd : ∀ᵐ x ∂μ, ‖fderiv ℝ f x‖ ≤ K) : MemLp (pullbackForm f u) p μ := by
  have h := (hu.of_measure_le_smul hC hmap).comp_of_map hf
  exact h.of_le_mul h.aestronglyMeasurable.pullbackForm
    (hd.mono fun _ hx ↦ norm_pullbackForm_le hx u)

section Lp

variable (hf : AEMeasurable f μ) (hC : C ≠ ⊤) (hmap : μ.map f ≤ C • ν)
  (hd : ∀ᵐ x ∂μ, ‖fderiv ℝ f x‖ ≤ K) [Fact (1 ≤ p)]

include hf hC hmap hd in
private theorem exists_pullbackFormL :
    ∃ T : Lp (Covector F k) p ν →L[ℝ] Lp (Covector E k) p μ,
      (∀ v, T v =ᵐ[μ] pullbackForm f v) ∧
      ‖T‖ ≤ √((finrank ℝ E).choose k) * (K : ℝ) ^ k * (C ^ (1 / p).toReal).toReal := by
  borelize (E →L[ℝ] F)
  let N (A : E →L[ℝ] F) : Covector F k →L[ℝ] Covector E k :=
    (Covector.ofCovectorL E k).symm.toContinuousLinearMap ∘L
      ContinuousAlternatingMap.compContinuousLinearMapCLM A ∘L
      (Covector.ofCovectorL F k).toContinuousLinearMap
  have hN : Continuous N := continuous_const.clm_comp
    (ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM.clm_comp continuous_const)
  have hval (x : E) (v : F → Covector F k) :
      N (fderiv ℝ f x) (v (f x)) = pullbackForm f v x := by
    simp [N, pullbackForm_apply]
  have hb : ∀ᵐ x ∂μ, ‖N (fderiv ℝ f x)‖ ≤ √((finrank ℝ E).choose k) * (K : ℝ) ^ k := by
    filter_upwards [hd] with x hx
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun α ↦ ?_
    rw [hval x (fun _ ↦ α)]
    exact norm_pullbackForm_le hx (fun _ ↦ α)
  obtain ⟨T, hT, hnorm⟩ := Lp.exists_weightedComp (p := p) (s := univ)
    MeasurableSet.univ.nullMeasurableSet hf.restrict hC (by simpa using hmap :
      (μ.restrict univ).map f ≤ C • ν)
    (hN.comp_aestronglyMeasurable (measurable_fderiv ℝ f).aestronglyMeasurable)
    (by positivity) hb (by simp)
  exact ⟨T, fun v ↦ (hT v).trans (.of_forall fun x ↦ hval x v), hnorm⟩

/-- Pullback on Lᵖ classes of forms. The pushforward bound controls precomposition, while
the derivative bound controls pointwise application in the alternating slots. -/
def pullbackFormL : Lp (Covector F k) p ν →L[ℝ] Lp (Covector E k) p μ :=
  (exists_pullbackFormL hf hC hmap hd).choose

/-- Pullback on Lᵖ classes can be computed using any representative. -/
theorem coeFn_pullbackFormL {v : Lp (Covector F k) p ν} (hv : v =ᵐ[ν] u) :
    pullbackFormL hf hC hmap hd v =ᵐ[μ] pullbackForm f u := by
  refine ((exists_pullbackFormL hf hC hmap hd).choose_spec.1 v).trans ?_
  filter_upwards [(QuasiMeasurePreserving.of_map_le_smul hf hmap).ae_eq_comp hv] with x hx
  simp only [Function.comp_apply] at hx
  simp only [pullbackForm_apply, hx]

/-- The Lᵖ norm bound for pullback, with separate factors for the derivative and the
distortion of measure. -/
theorem norm_pullbackFormL_le (v : Lp (Covector F k) p ν) :
    ‖pullbackFormL hf hC hmap hd v‖ ≤
      √((finrank ℝ E).choose k) * (K : ℝ) ^ k * (C ^ (1 / p).toReal).toReal * ‖v‖ := by
  exact (pullbackFormL hf hC hmap hd).le_of_opNorm_le
    (exists_pullbackFormL hf hC hmap hd).choose_spec.2 v

/-- Pullback by the identity fixes every Lᵖ class. -/
@[simp]
theorem pullbackFormL_id_apply (hi : AEMeasurable (id : E → E) μ)
    (hm : μ.map id ≤ C • μ) (hD : ∀ᵐ x ∂μ, ‖fderiv ℝ (id : E → E) x‖ ≤ K)
    (v : Lp (Covector E k) p μ) : pullbackFormL hi hC hm hD v = v := by
  apply Lp.ext
  simpa only [pullbackForm_id] using coeFn_pullbackFormL hi hC hm hD (v := v) .rfl

end Lp

end TauCeti

namespace OpenPartialHomeomorph

open TauCeti

/-- Pullback by a bi-Lipschitz chart followed by pullback by its inverse fixes every
Lᵖ covector field, without any weak differentiability assumption. -/
@[simp↓]
theorem pullbackFormL_symm_pullbackFormL {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : OpenPartialHomeomorph E E) {K L : ℝ≥0} (he : LipschitzOnWith K e e.source)
    (hi : LipschitzOnWith L e.symm e.target) {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}
    (v : Lp (Covector E k) p (volume.restrict e.target)) :
    pullbackFormL (e.symm.continuousOn.aemeasurable e.open_target.measurableSet)
      (by finiteness) (e.symm.map_restrict_volume_le_smul he) (hi.ae_norm_fderiv_le ℝ e.open_target)
      (pullbackFormL (e.continuousOn.aemeasurable e.open_source.measurableSet)
        (by finiteness) (e.map_restrict_volume_le_smul hi) (he.ae_norm_fderiv_le ℝ e.open_source)
        v) = v := by
  have hq := QuasiMeasurePreserving.of_map_le_smul
    (e.symm.continuousOn.aemeasurable e.open_target.measurableSet)
    (e.symm.map_restrict_volume_le_smul he)
  have hdiff : ∀ᵐ x ∂volume.restrict e.source, DifferentiableAt ℝ e x :=
    (ae_restrict_iff' e.open_source.measurableSet).mpr
      (he.locallyLipschitzOn.ae_differentiableAt_of_mem e.open_source)
  apply Lp.ext
  refine (coeFn_pullbackFormL _ _ _ _ (coeFn_pullbackFormL _ _ _ _ (v := v) .rfl)).trans ?_
  filter_upwards [ae_restrict_mem e.open_target.measurableSet, hq.ae hdiff,
    ae_restrict_of_ae (hi.locallyLipschitzOn.ae_differentiableAt_of_mem
      (μ := volume) e.open_target)] with x hx hd hd'
  ext t
  simp only [ofCovector_pullbackForm, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Function.comp_def, e.right_inv hx, e.fderiv_apply_fderiv_symm_apply hx hd (hd' hx)]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (e : OpenPartialHomeomorph E E)
  {K L : ℝ≥0} (he : LipschitzOnWith K e e.source) (hi : LipschitzOnWith L e.symm e.target)
  (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)

/-- Pullback on the ambient Lᵖ spaces of forms by a bi-Lipschitz chart. -/
def lpFormEquiv :
    Lp (Covector E k) p (volume.restrict e.target) ≃L[ℝ]
      Lp (Covector E k) p (volume.restrict e.source) :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (pullbackFormL (e.continuousOn.aemeasurable e.open_source.measurableSet)
      (by finiteness) (e.map_restrict_volume_le_smul hi) (he.ae_norm_fderiv_le ℝ e.open_source))
    (pullbackFormL (e.symm.continuousOn.aemeasurable e.open_target.measurableSet)
      (by finiteness) (e.symm.map_restrict_volume_le_smul he)
      (hi.ae_norm_fderiv_le ℝ e.open_target))
    (ContinuousLinearMap.ext (e.symm.pullbackFormL_symm_pullbackFormL hi he))
    (ContinuousLinearMap.ext (e.pullbackFormL_symm_pullbackFormL he hi))

/-- The inverse equivalence is pullback by the inverse chart. -/
@[simp]
theorem lpFormEquiv_symm : (e.lpFormEquiv he hi p k).symm = e.symm.lpFormEquiv hi he p k := by
  unfold lpFormEquiv
  exact ContinuousLinearEquiv.symm_ofContinuousLinearMap _ _ _ _

/-- The equivalence acts by the bounded Lᵖ pullback. -/
theorem lpFormEquiv_apply (v : Lp (Covector E k) p (volume.restrict e.target)) :
    e.lpFormEquiv he hi p k v =
      pullbackFormL (e.continuousOn.aemeasurable e.open_source.measurableSet)
        (by finiteness) (e.map_restrict_volume_le_smul hi) (he.ae_norm_fderiv_le ℝ e.open_source)
        v := by
  unfold lpFormEquiv
  exact congrFun (ContinuousLinearEquiv.coe_ofContinuousLinearMap _ _ _ _) v

variable {p k}

/-- Pullbacks along a chart and then its inverse cancel on Lᵖ forms. -/
@[simp↓]
theorem lpFormEquiv_symm_lpFormEquiv (v : Lp (Covector E k) p (volume.restrict e.target)) :
    e.symm.lpFormEquiv hi he p k (e.lpFormEquiv he hi p k v) = v := by
  rw [← lpFormEquiv_symm]
  exact (e.lpFormEquiv he hi p k).symm_apply_apply v

/-- Pullbacks along the inverse chart and then the chart cancel on Lᵖ forms. -/
@[simp↓]
theorem lpFormEquiv_lpFormEquiv_symm (v : Lp (Covector E k) p (volume.restrict e.source)) :
    e.lpFormEquiv he hi p k (e.symm.lpFormEquiv hi he p k v) = v := by
  rw [← lpFormEquiv_symm]
  exact (e.lpFormEquiv he hi p k).apply_symm_apply v

end OpenPartialHomeomorph
