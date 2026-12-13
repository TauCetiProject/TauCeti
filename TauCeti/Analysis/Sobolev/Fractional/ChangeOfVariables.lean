/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Fractional.Basic
public import TauCeti.MeasureTheory.Function.Lp.Precomposition
public import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Bi-Lipschitz changes of variables in fractional Sobolev spaces

For a bi-Lipschitz map between open sets in a Euclidean space, precomposition is a continuous
linear equivalence on `W^{s,p}`. This allows one to flatten a Lipschitz graph before extending a
function by reflection (compare Di Nezza, Palatucci and Valdinoci, *Hitchhiker's guide to the
fractional Sobolev spaces*, Theorem 5.4).

We use the two coordinates of `TauCeti.slobodeckijGraph`. The volume distortion follows from
`LipschitzOnWith.map_restrict_euclideanHausdorffMeasure_le_smul_of_leftInvOn`; on pairs there
are two such factors and a distortion of the distance kernel. Thus `Lp.compOfMapLeSmul` applies
to both the function and its difference field. This argument also works for vector-valued
functions and does not require differentiability or a choice of pointwise representatives.
-/

public section

noncomputable section

open MeasureTheory Module
open scoped ENNReal NNReal

namespace OpenPartialHomeomorph

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (e : OpenPartialHomeomorph E E) {K : ℝ≥0}

/-- The two pushforward bounds for the fractional Sobolev graph. For `K ≥ 1` and
`q = d + sp ≥ 0`, their factors are `K^d` on values and `K^(q + 2d)` on differences. -/
theorem map_volume_and_slobodeckijMeasure_le (he : LipschitzOnWith K e e.source)
    (hi : LipschitzOnWith K e.symm e.target) (s : ℝ) (p : ℝ≥0∞) :
    (volume.restrict e.source).map e ≤ (K : ℝ≥0∞) ^ finrank ℝ E • volume.restrict e.target ∧
    (slobodeckijMeasure (volume.restrict e.source) s p).map (Prod.map e e) ≤
      ((↑(max K 1) : ℝ≥0∞) ^ |(finrank ℝ E : ℝ) + s * p.toReal| *
        ((K : ℝ≥0∞) ^ finrank ℝ E) ^ 2) • slobodeckijMeasure (volume.restrict e.target) s p := by
  have hm := e.continuousOn.aemeasurable (μ := volume) e.open_source.measurableSet
  have hv : (volume.restrict e.source).map e ≤
      (K : ℝ≥0∞) ^ finrank ℝ E • volume.restrict e.target := by
    have hi' : LipschitzOnWith K e.symm (e '' e.source) := e.image_source_eq_target.symm ▸ hi
    simpa only [InnerProductSpace.euclideanHausdorffMeasure_eq_volume, e.image_source_eq_target]
      using hi'.map_restrict_euclideanHausdorffMeasure_le_smul_of_leftInvOn e.leftInvOn
        e.continuousOn (finrank ℝ E) e.open_source.measurableSet.nullMeasurableSet
  refine ⟨hv, ?_⟩
  let μ := volume.restrict e.source
  let ν := volume.restrict e.target
  let q := (finrank ℝ E : ℝ) + s * p.toReal
  let w := fun z : E × E => (‖z.1 - z.2‖ₑ ^ q)⁻¹
  let A := (↑(max K 1) : ℝ≥0∞) ^ |q|
  let B := (K : ℝ≥0∞) ^ finrank ℝ E
  have hp : (μ.prod μ).map (Prod.map e e) ≤ B ^ 2 • ν.prod ν := by
    rw [← Measure.map_prod_map_of_aemeasurable μ μ hm hm]
    refine (Measure.prod_mono hv hv).trans_eq ?_
    rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, sq]
  have hw : w ≤ᵐ[μ.prod μ] A • (w ∘ Prod.map e e) := by
    have hx : ∀ᵐ x ∂μ, x ∈ e.source := ae_restrict_mem e.open_source.measurableSet
    filter_upwards [Measure.ae_prod_fst_and_snd hx hx] with z hz
    -- Positive kernel exponents use the forward bound, negative ones the inverse bound.
    simp only [w, A, Pi.smul_apply, smul_eq_mul, Function.comp_apply, Prod.map_fst, Prod.map_snd,
      ← eDist_eq_eNorm_sub]
    rcases le_total 0 q with hq | hq
    · rw [abs_of_nonneg hq]
      have h := ENNReal.rpow_le_rpow ((he.weaken (le_max_left K 1)) hz.1 hz.2) hq
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq] at h
      have h₀ : 0 < (↑(max K 1) : ℝ≥0∞) ^ q := ENNReal.rpow_pos_of_nonneg (by positivity) hq
      have ht : (↑(max K 1) : ℝ≥0∞) ^ q ≠ ∞ := by finiteness
      have hiq := ENNReal.inv_le_inv.mpr h
      rw [ENNReal.mul_inv (.inl h₀.ne') (.inl ht)] at hiq
      exact (ENNReal.mul_inv_cancel_left h₀.ne' ht).symm.le.trans (mul_le_mul_right hiq _)
    · have h := (hi.weaken (le_max_left K 1)) (e.map_source hz.1) (e.map_source hz.2)
      rw [e.left_inv hz.1, e.left_inv hz.2] at h
      rw [abs_of_nonpos hq, ← ENNReal.rpow_neg, ← ENNReal.rpow_neg,
        ← ENNReal.mul_rpow_of_nonneg _ _ (neg_nonneg.mpr hq)]
      exact ENNReal.rpow_le_rpow h (neg_nonneg.mpr hq)
  rw [slobodeckijMeasure_def, slobodeckijMeasure_def]
  refine (Measure.map_mono_of_aemeasurable (withDensity_mono hw)
    ((hm.prodMap hm).mono_ac (withDensity_absolutelyContinuous _ _))).trans ?_
  rw [withDensity_smul' A _ (ENNReal.rpow_ne_top_of_nonneg (abs_nonneg _) ENNReal.coe_ne_top),
    Measure.map_smul _ ((hm.prodMap hm).mono_ac (withDensity_absolutelyContinuous _ _)),
    Measure.map_withDensity_comp (hm.prodMap hm) (by unfold w; fun_prop), ← smul_smul,
    ← withDensity_smul_measure (B ^ 2)]
  gcongr
  exact Measure.le_iff.2 fun t ht => by
    rw [withDensity_apply _ ht, withDensity_apply _ ht]
    exact lintegral_mono' (Measure.restrict_mono le_rfl hp) le_rfl

end OpenPartialHomeomorph

namespace TauCeti.FractionalSobolev

variable {𝕜 X E : Type*} [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {F : Type*} [MeasurableSpace F] {μ : Measure E} {s : ℝ} {p : ℝ≥0∞}

private theorem prodMap_aemeasurable {φ : E → F} (hm : AEMeasurable φ μ) :
    AEMeasurable (Prod.map φ φ) (slobodeckijMeasure μ s p) := by
  rw [slobodeckijMeasure_def]
  exact (hm.prodMap hm).mono_ac (withDensity_absolutelyContinuous _ _)

variable [NormedAddCommGroup F] [NormedSpace ℝ F] {ν : Measure F} [Fact (1 ≤ p)]

-- Pull the two coordinates back separately. The defining equation of the graph is preserved
-- because forming differences commutes with precomposition.
private theorem comp_mem_graph {φ : E → F} {C D : ℝ≥0∞}
    (hm : AEMeasurable φ μ) (hC : C ≠ ∞) (hD : D ≠ ∞) (hv : μ.map φ ≤ C • ν)
    (hw : (slobodeckijMeasure μ s p).map (Prod.map φ φ) ≤ D • slobodeckijMeasure ν s p)
    (u : SlobodeckijGraphLp X ν s p) (hu : u ∈ slobodeckijGraph 𝕜 X ν s p) :
    (Lp.compOfMapLeSmul 𝕜 hm hC hv).withLpProdMap 1
      (Lp.compOfMapLeSmul 𝕜 (prodMap_aemeasurable hm) hD hw) u ∈ slobodeckijGraph 𝕜 X μ s p := by
  have hm' := prodMap_aemeasurable (s := s) (p := p) hm
  have hf := Lp.coeFn_compOfMapLeSmul (𝕜 := 𝕜) hm hC hv u.fst
  have hg := Lp.coeFn_compOfMapLeSmul (𝕜 := 𝕜) hm' hD hw u.snd
  have hsub := (QuasiMeasurePreserving.of_map_le_smul hm' hw).ae_eq_comp
    (mem_slobodeckijGraph_iff.mp hu)
  simp only [mem_slobodeckijGraph_iff, ContinuousLinearMap.withLpProdMap_apply,
    WithLp.toLp_fst, WithLp.toLp_snd]
  refine (hg.trans hsub).trans ?_
  have hac : slobodeckijMeasure μ s p ≪ μ.prod μ := by
    rw [slobodeckijMeasure_def]
    exact withDensity_absolutelyContinuous _ _
  filter_upwards [hac.ae_le (Measure.ae_prod_fst_and_snd hf hf)] with z hz
  exact congrArg₂ (· - ·) hz.1.symm hz.2.symm

section Comp

variable {φ : E → F} {C D : ℝ≥0∞} (hm : AEMeasurable φ μ) (hC : C ≠ ∞) (hD : D ≠ ∞)
  (hv : μ.map φ ≤ C • ν)
  (hw : (slobodeckijMeasure μ s p).map (Prod.map φ φ) ≤ D • slobodeckijMeasure ν s p)

variable (𝕜 X) in
/-- Precomposition on the fractional Sobolev graph for a map with bounded distortion of
both the base measure and the Gagliardo measure. -/
def compOfMapLeSmul : FractionalSobolev 𝕜 X ν s p →L[𝕜] FractionalSobolev 𝕜 X μ s p :=
  ((Lp.compOfMapLeSmul 𝕜 hm hC hv).withLpProdMap 1
    (Lp.compOfMapLeSmul 𝕜 (prodMap_aemeasurable hm) hD hw)).restrict
      (comp_mem_graph hm hC hD hv hw)

/-- The underlying `Lᵖ` class is the ordinary `Lᵖ` pullback. -/
@[simp]
theorem toLp_compOfMapLeSmul (u : FractionalSobolev 𝕜 X ν s p) :
    toLp 𝕜 X μ s p (compOfMapLeSmul 𝕜 X hm hC hD hv hw u) =
      Lp.compOfMapLeSmul 𝕜 hm hC hv (toLp 𝕜 X ν s p u) := by
  rw [compOfMapLeSmul, toLp_apply, ContinuousLinearMap.coe_restrict_apply,
    ContinuousLinearMap.withLpProdMap_apply, WithLp.toLp_fst, toLp_apply]

/-- The larger of the two `Lᵖ` distortion bounds controls the fractional Sobolev norm. -/
theorem norm_compOfMapLeSmul_le (u : FractionalSobolev 𝕜 X ν s p) :
    ‖compOfMapLeSmul 𝕜 X hm hC hD hv hw u‖ ≤
      max (C ^ (1 / p).toReal).toReal (D ^ (1 / p).toReal).toReal * ‖u‖ := by
  rw [← Submodule.norm_coe, compOfMapLeSmul, ContinuousLinearMap.coe_restrict_apply,
    ContinuousLinearMap.withLpProdMap_apply, ← Submodule.norm_coe u]
  refine WithLp.prod_mul_norm_le_mul_norm (c := 1) ?_ ?_ |>.trans' (one_mul _).symm.le
  · rw [one_mul, WithLp.toLp_fst]
    exact (Lp.norm_compOfMapLeSmul_le hm hC hv _).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · rw [one_mul, WithLp.toLp_snd]
    exact (Lp.norm_compOfMapLeSmul_le (prodMap_aemeasurable hm) hD hw _).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end Comp

end TauCeti.FractionalSobolev

namespace OpenPartialHomeomorph

open TauCeti TauCeti.FractionalSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (e : OpenPartialHomeomorph E E) {K : ℝ≥0}
  (he : LipschitzOnWith K e e.source) (hi : LipschitzOnWith K e.symm e.target)
  {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable (𝕜 X s p) in
private def pullback : FractionalSobolev 𝕜 X (volume.restrict e.target) s p →L[𝕜]
    FractionalSobolev 𝕜 X (volume.restrict e.source) s p :=
  compOfMapLeSmul 𝕜 X (e.continuousOn.aemeasurable e.open_source.measurableSet)
    (by finiteness) (by finiteness) (e.map_volume_and_slobodeckijMeasure_le he hi s p).1
    (e.map_volume_and_slobodeckijMeasure_le he hi s p).2

private theorem toLp_pullback_ae (u : FractionalSobolev 𝕜 X (volume.restrict e.target) s p) :
    toLp 𝕜 X _ s p (e.pullback he hi 𝕜 X s p u) =ᵐ[volume.restrict e.source]
      (toLp 𝕜 X _ s p u) ∘ e := by
  rw [pullback, toLp_compOfMapLeSmul]
  exact Lp.coeFn_compOfMapLeSmul _ _ _ _

private theorem pullback_symm_pullback (u : FractionalSobolev 𝕜 X (volume.restrict e.target) s p) :
    e.symm.pullback hi he 𝕜 X s p (e.pullback he hi 𝕜 X s p u) = u := by
  have h := QuasiMeasurePreserving.of_map_le_smul
    (e.symm.continuousOn.aemeasurable e.open_target.measurableSet)
    (e.symm.map_volume_and_slobodeckijMeasure_le hi he s p).1
  refine FractionalSobolev.ext (Lp.ext ((e.symm.toLp_pullback_ae hi he _).trans
    ((h.ae_eq_comp (e.toLp_pullback_ae he hi u)).trans ?_)))
  filter_upwards [ae_restrict_mem e.open_target.measurableSet] with x hx
  exact congrArg (toLp 𝕜 X _ s p u) (e.right_inv hx)

variable (𝕜 X s p) in
/-- **Bi-Lipschitz change of variables in `W^{s,p}`**. Precomposition with `e` is a continuous
linear equivalence from the fractional Sobolev space on its target to that on its source. -/
def fractionalSobolevEquiv : FractionalSobolev 𝕜 X (volume.restrict e.target) s p ≃L[𝕜]
    FractionalSobolev 𝕜 X (volume.restrict e.source) s p :=
  ContinuousLinearEquiv.ofContinuousLinearMap (e.pullback he hi 𝕜 X s p)
    (e.symm.pullback hi he 𝕜 X s p)
    (ContinuousLinearMap.ext (e.symm.pullback_symm_pullback hi he))
    (ContinuousLinearMap.ext (e.pullback_symm_pullback he hi))

variable (𝕜 X s p) in
/-- The inverse change of variables is precomposition with the inverse chart. -/
@[simp]
theorem fractionalSobolevEquiv_symm :
    (e.fractionalSobolevEquiv he hi 𝕜 X s p).symm = e.symm.fractionalSobolevEquiv hi he 𝕜 X s p :=
  (rfl)

/-- On the graph the change of variables acts by the two dominated pullbacks. -/
theorem fractionalSobolevEquiv_apply (u : FractionalSobolev 𝕜 X (volume.restrict e.target) s p) :
    e.fractionalSobolevEquiv he hi 𝕜 X s p u =
      compOfMapLeSmul 𝕜 X (e.continuousOn.aemeasurable e.open_source.measurableSet)
        (by finiteness) (by finiteness) (e.map_volume_and_slobodeckijMeasure_le he hi s p).1
        (e.map_volume_and_slobodeckijMeasure_le he hi s p).2 u :=
  (rfl)

/-- The value of the pullback is `u ∘ e` almost everywhere on the source. -/
theorem toLp_fractionalSobolevEquiv_ae (u : FractionalSobolev 𝕜 X (volume.restrict e.target) s p) :
    toLp 𝕜 X _ s p (e.fractionalSobolevEquiv he hi 𝕜 X s p u) =ᵐ[volume.restrict e.source]
      (toLp 𝕜 X _ s p u) ∘ e := by
  rw [fractionalSobolevEquiv_apply]
  simpa only [pullback] using e.toLp_pullback_ae he hi u

/-- Quantitative change of variables. Both this equivalence and its inverse are bounded
in terms of the dimension, order, exponent and common Lipschitz constant alone. -/
theorem norm_fractionalSobolevEquiv_le (u : FractionalSobolev 𝕜 X (volume.restrict e.target) s p) :
    ‖e.fractionalSobolevEquiv he hi 𝕜 X s p u‖ ≤
      max (((K : ℝ≥0∞) ^ finrank ℝ E) ^ (1 / p).toReal).toReal
        (((↑(max K 1) : ℝ≥0∞) ^ |(finrank ℝ E : ℝ) + s * p.toReal| *
          ((K : ℝ≥0∞) ^ finrank ℝ E) ^ 2) ^ (1 / p).toReal).toReal * ‖u‖ := by
  rw [fractionalSobolevEquiv_apply]
  exact norm_compOfMapLeSmul_le _ _ _ _ _ u

end OpenPartialHomeomorph
