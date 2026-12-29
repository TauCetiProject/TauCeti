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
import TauCeti.MeasureTheory.Measure.Prod.Map
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Topology.EMetricSpace.Rpow

/-!
# Bi-Lipschitz changes of variables in fractional Sobolev spaces

For `0 < s < 1` and `1 ≤ p < ∞`, precomposition with a bi-Lipschitz bijection between open sets in
Euclidean space gives a continuous linear equivalence between their `W^{s,p}` spaces. This allows
one to flatten a Lipschitz graph before extending a function by reflection (compare Di Nezza,
Palatucci and Valdinoci, *Hitchhiker's guide to the fractional Sobolev spaces*, Theorem 5.4).

More generally, the equivalence holds for the first-difference graph `TauCeti.FractionalSobolev`
for every real `s` and `1 ≤ p ≤ ∞`. We use the two coordinates of `TauCeti.slobodeckijGraph`.
The volume distortion follows from
`LipschitzOnWith.map_restrict_euclideanHausdorffMeasure_le_smul_of_leftInvOn`; on pairs there
are two such factors and a distortion of the distance kernel. Thus `Lp.compOfMapLeSmul` applies
to both the function and its difference field. This argument also works for vector-valued
functions and does not require differentiability or a choice of pointwise representatives.

When the map preserves the measure, only the kernel is distorted: for a measure-preserving
`K`-Lipschitz map `f` and `d + s p ≥ 0`, the energy of `g ∘ f` is at most `(max K 1) ^ (d + s p)`
times that of `g` (`MeasureTheory.MeasurePreserving.slobodeckijEnergy_comp_le`). This bound holds
for functions rather than classes of finite energy, so it also applies to operators, such as
extensions by reflection, that are defined on all of `Lᵖ`. It is a case of
`AEMeasurable.slobodeckijEnergy_comp_le_of_map_le`, in which the map need only be Lipschitz on a
set carrying the measure, may go to a space of another dimension and may distort the measure by a
bounded factor, as the projection of a Lipschitz graph to its base does.
-/

public section

noncomputable section

open MeasureTheory Module
open scoped ENNReal NNReal

namespace TauCeti

/-- **Energy under a Lipschitz map of bounded volume distortion.** Let `f : E → F` be almost
everywhere measurable for `μ` and `K`-Lipschitz on a set `S` carrying `μ`, and let it push `μ`
forward to at most `c ν`, where `ν` is s-finite. If the energies of order `s` on `E` and of order
`t` on `F` have the same nonnegative kernel exponent, `dim E + s p = dim F + t p ≥ 0`, then for
every `g` almost everywhere strongly measurable for `ν` the energy of `g ∘ f` for `μ` is at most
`(max K 1) ^ (dim E + s p) c²` times that of `g` for `ν`. The spaces may have different dimensions:
`f` can be the projection of a graph in `ℝ × F` to `F`. A globally Lipschitz `f` is the case
`S = Set.univ`. -/
theorem _root_.AEMeasurable.slobodeckijEnergy_comp_le_of_map_le {E F X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [MeasurableSpace F] [OpensMeasurableSpace F] [SecondCountableTopology F]
    [NormedAddCommGroup X]
    {μ : Measure E} {ν : Measure F} [SFinite ν] {f : E → F} {K : ℝ≥0} {c : ℝ≥0∞}
    {s t : ℝ} {p : ℝ≥0∞} (hf : AEMeasurable f μ) (hfν : μ.map f ≤ c • ν) {S : Set E}
    (hS : ∀ᵐ x ∂μ, x ∈ S) (hfK : LipschitzOnWith K f S)
    (hr : 0 ≤ (finrank ℝ E : ℝ) + s * p.toReal)
    (hst : (finrank ℝ E : ℝ) + s * p.toReal = (finrank ℝ F : ℝ) + t * p.toReal) {g : F → X}
    (hg : AEStronglyMeasurable g ν) :
    slobodeckijEnergy μ s p (g ∘ f) ≤
      (↑(max K 1) : ℝ≥0∞) ^ ((finrank ℝ E : ℝ) + s * p.toReal) * c ^ 2 *
        slobodeckijEnergy ν t p g := by
  by_cases hμ : SFinite μ
  swap
  · simp [slobodeckijEnergy_def, Measure.prod_eq_zero_of_not_sfinite hμ]
  set r := (finrank ℝ E : ℝ) + s * p.toReal
  set G : F × F → ℝ≥0∞ := fun z ↦ ‖g z.1 - g z.2‖ₑ ^ p.toReal / ‖z.1 - z.2‖ₑ ^ r
  have hG : AEMeasurable G (ν.prod ν) :=
    ((hg.comp_fst.sub hg.comp_snd).eNorm.pow_const _).div (by fun_prop)
  have hmap : (μ.prod μ).map (Prod.map f f) ≤ c ^ 2 • ν.prod ν :=
    sq c ▸ hf.map_prodMap_le_smul hf hfν hfν
  have hG' : AEMeasurable G ((μ.prod μ).map (Prod.map f f)) :=
    hG.mono_ac ((Measure.absolutelyContinuous_of_le hmap).trans Measure.smul_absolutelyContinuous)
  calc slobodeckijEnergy μ s p (g ∘ f)
      ≤ ∫⁻ z, (↑(max K 1) : ℝ≥0∞) ^ r * G (Prod.map f f z) ∂μ.prod μ := by
        rw [slobodeckijEnergy_def]
        refine lintegral_mono_ae ?_
        filter_upwards [Measure.ae_prod_fst_and_snd hS hS] with z hz
        simp only [G, Function.comp_apply, Prod.map_fst, Prod.map_snd, div_eq_mul_inv]
        rw [mul_left_comm]
        gcongr
        simpa only [eDist_eq_eNorm_sub] using
          hfK.inv_edist_rpow_le hr hz.1 hz.2
    _ = (↑(max K 1) : ℝ≥0∞) ^ r * ∫⁻ z, G z ∂(μ.prod μ).map (Prod.map f f) := by
        rw [lintegral_const_mul' _ _ (by finiteness), lintegral_map' hG' (hf.prodMap hf)]
    _ ≤ (↑(max K 1) : ℝ≥0∞) ^ r * ∫⁻ z, G z ∂(c ^ 2 • ν.prod ν) := by
        gcongr
    _ = _ := by
        rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc, slobodeckijEnergy_def, ← hst]

end TauCeti

namespace MeasureTheory.MeasurePreserving

open TauCeti

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] [SecondCountableTopology E] [NormedAddCommGroup X]
  {μ ν : Measure E} {f : E → E} {K : ℝ≥0} {s : ℝ} {p : ℝ≥0∞}

/-- **Energy under a measure-preserving Lipschitz map.** If `f` carries `μ` to `ν` and is
`K`-Lipschitz, then for `d + s p ≥ 0` the Gagliardo–Slobodeckij energy of `g ∘ f` for `μ` is at
most `(max K 1) ^ (d + s p)` times that of `g` for `ν`. In particular an isometry preserving the
measure does not increase the energy. -/
theorem slobodeckijEnergy_comp_le (hf : MeasurePreserving f μ ν) (hfK : LipschitzWith K f)
    (hr : 0 ≤ (finrank ℝ E : ℝ) + s * p.toReal) {g : E → X} (hg : AEStronglyMeasurable g ν) :
    slobodeckijEnergy μ s p (g ∘ f) ≤
      (↑(max K 1) : ℝ≥0∞) ^ ((finrank ℝ E : ℝ) + s * p.toReal) * slobodeckijEnergy ν s p g := by
  by_cases hμ : SFinite μ
  swap
  · simp [slobodeckijEnergy_def, Measure.prod_eq_zero_of_not_sfinite hμ]
  have : SFinite ν := hf.map_eq ▸ inferInstance
  simpa using hf.aemeasurable.slobodeckijEnergy_comp_le_of_map_le (c := 1)
    (by rw [one_smul, hf.map_eq]) (ae_of_all _ Set.mem_univ) hfK.lipschitzOnWith hr rfl hg

end MeasureTheory.MeasurePreserving

namespace OpenPartialHomeomorph

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (e : OpenPartialHomeomorph E E) {K : ℝ≥0}

/-- The Gagliardo measure pushed forward by a bi-Lipschitz chart is dominated by a multiple
of the target Gagliardo measure. For `K ≥ 1` and `q = d + sp ≥ 0`, the factor is `K^(q + 2d)`. -/
theorem map_slobodeckijMeasure_le (he : LipschitzOnWith K e e.source)
    (hi : LipschitzOnWith K e.symm e.target) (s : ℝ) (p : ℝ≥0∞) :
    (slobodeckijMeasure (volume.restrict e.source) s p).map (Prod.map e e) ≤
      ((↑(max K 1) : ℝ≥0∞) ^ |(finrank ℝ E : ℝ) + s * p.toReal| *
        ((K : ℝ≥0∞) ^ finrank ℝ E) ^ 2) • slobodeckijMeasure (volume.restrict e.target) s p := by
  have hm := e.continuousOn.aemeasurable (μ := volume) e.open_source.measurableSet
  have hv := e.map_restrict_volume_le_smul hi
  let μ := volume.restrict e.source
  let ν := volume.restrict e.target
  let q := (finrank ℝ E : ℝ) + s * p.toReal
  let w := fun z : E × E => (‖z.1 - z.2‖ₑ ^ q)⁻¹
  let A := (↑(max K 1) : ℝ≥0∞) ^ |q|
  let B := (K : ℝ≥0∞) ^ finrank ℝ E
  have hp : (μ.prod μ).map (Prod.map e e) ≤ B ^ 2 • ν.prod ν :=
    sq B ▸ hm.map_prodMap_le_smul hm hv hv
  have hw : w ≤ᵐ[μ.prod μ] A • (w ∘ Prod.map e e) := by
    have hx : ∀ᵐ x ∂μ, x ∈ e.source := ae_restrict_mem e.open_source.measurableSet
    filter_upwards [Measure.ae_prod_fst_and_snd hx hx] with z hz
    simpa only [w, A, Pi.smul_apply, smul_eq_mul, Function.comp_apply, Prod.map_fst, Prod.map_snd,
      ← eDist_eq_eNorm_sub] using e.inv_edist_rpow_le he hi q hz.1 hz.2
  have hprod := hm.prodMap hm
  rw [slobodeckijMeasure_def, slobodeckijMeasure_def]
  refine (Measure.map_mono_of_aemeasurable (withDensity_mono hw) (hprod.withDensity _)).trans ?_
  rw [withDensity_smul' A _ (ENNReal.rpow_ne_top_of_nonneg (abs_nonneg _) ENNReal.coe_ne_top),
    Measure.map_smul _ (hprod.withDensity _),
    Measure.map_withDensity_comp hprod (by unfold w; fun_prop), ← smul_smul,
    ← withDensity_smul_measure (B ^ 2)]
  gcongr

end OpenPartialHomeomorph

namespace TauCeti.FractionalSobolev

variable {𝕜 X E : Type*} [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {F : Type*} [MeasurableSpace F] {μ : Measure E} {s : ℝ} {p : ℝ≥0∞}

private theorem prodMap_aemeasurable {φ : E → F} (hm : AEMeasurable φ μ) :
    AEMeasurable (Prod.map φ φ) (slobodeckijMeasure μ s p) := by
  rw [slobodeckijMeasure_def]
  exact (hm.prodMap hm).withDensity _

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
  filter_upwards [ae_slobodeckijMeasure_fst_and_snd hf] with z hz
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
    (by finiteness) (by finiteness) (e.map_restrict_volume_le_smul hi)
    (e.map_slobodeckijMeasure_le he hi s p)

private theorem coeFn_toLp_pullback (u : FractionalSobolev 𝕜 X (volume.restrict e.target) s p) :
    toLp 𝕜 X _ s p (e.pullback he hi 𝕜 X s p u) =ᵐ[volume.restrict e.source]
      (toLp 𝕜 X _ s p u) ∘ e := by
  rw [pullback, toLp_compOfMapLeSmul]
  exact Lp.coeFn_compOfMapLeSmul _ _ _ _

private theorem pullback_symm_pullback (u : FractionalSobolev 𝕜 X (volume.restrict e.target) s p) :
    e.symm.pullback hi he 𝕜 X s p (e.pullback he hi 𝕜 X s p u) = u := by
  have h := QuasiMeasurePreserving.of_map_le_smul
    (e.symm.continuousOn.aemeasurable e.open_target.measurableSet)
    (e.symm.map_restrict_volume_le_smul he)
  refine FractionalSobolev.ext (Lp.ext ((e.symm.coeFn_toLp_pullback hi he _).trans
    ((h.ae_eq_comp (e.coeFn_toLp_pullback he hi u)).trans ?_)))
  filter_upwards [ae_restrict_mem e.open_target.measurableSet] with x hx
  exact congrArg (toLp 𝕜 X _ s p u) (e.right_inv hx)

variable (𝕜 X s p) in
/-- **Bi-Lipschitz change of variables**. Precomposition with `e` is a continuous linear
equivalence from the first-difference graph `TauCeti.FractionalSobolev` on its target to that on
its source. For `0 < s < 1` and `1 ≤ p < ∞`, these graphs realize the classical fractional
Sobolev spaces `W^{s,p}`. -/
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
  -- `ofContinuousLinearMap` stores the two pullbacks, and `e.symm.symm` is definitionally `e`.
  (rfl)

/-- On the graph the change of variables acts by the two dominated pullbacks. -/
theorem fractionalSobolevEquiv_apply (u : FractionalSobolev 𝕜 X (volume.restrict e.target) s p) :
    e.fractionalSobolevEquiv he hi 𝕜 X s p u =
      compOfMapLeSmul 𝕜 X (e.continuousOn.aemeasurable e.open_source.measurableSet)
        (by finiteness) (by finiteness) (e.map_restrict_volume_le_smul hi)
        (e.map_slobodeckijMeasure_le he hi s p) u :=
  (rfl)

/-- The value of the pullback is `u ∘ e` almost everywhere on the source. -/
theorem coeFn_toLp_fractionalSobolevEquiv
    (u : FractionalSobolev 𝕜 X (volume.restrict e.target) s p) :
    toLp 𝕜 X _ s p (e.fractionalSobolevEquiv he hi 𝕜 X s p u) =ᵐ[volume.restrict e.source]
      (toLp 𝕜 X _ s p u) ∘ e :=
  -- The forward map of `fractionalSobolevEquiv` is definitionally `e.pullback`.
  e.coeFn_toLp_pullback he hi u

/-- Precomposition with `e` is bounded in terms of the dimension, order, exponent and common
Lipschitz constant alone. For the inverse, rewrite with `fractionalSobolevEquiv_symm` and apply
this lemma to `e.symm` to obtain the same bound. -/
theorem norm_fractionalSobolevEquiv_le (u : FractionalSobolev 𝕜 X (volume.restrict e.target) s p) :
    ‖e.fractionalSobolevEquiv he hi 𝕜 X s p u‖ ≤
      max (((K : ℝ≥0∞) ^ finrank ℝ E) ^ (1 / p).toReal).toReal
        (((↑(max K 1) : ℝ≥0∞) ^ |(finrank ℝ E : ℝ) + s * p.toReal| *
          ((K : ℝ≥0∞) ^ finrank ℝ E) ^ 2) ^ (1 / p).toReal).toReal * ‖u‖ := by
  rw [fractionalSobolevEquiv_apply]
  exact norm_compOfMapLeSmul_le _ _ _ _ _ u

end OpenPartialHomeomorph
