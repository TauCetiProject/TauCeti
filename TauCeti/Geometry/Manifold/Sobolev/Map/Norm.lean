/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Measure.AEMeasurableMap
public import TauCeti.Geometry.Manifold.Measure.MemLpLoc
public import TauCeti.Geometry.Manifold.Measure.PositiveDensity
public import TauCeti.Geometry.Manifold.MFDeriv.Norm
public import TauCeti.Geometry.Manifold.Sobolev.Map.WeakDifferential
import TauCeti.Geometry.Manifold.Measure.AEMeasurableMap.Density
import TauCeti.MeasureTheory.Function.StronglyMeasurable.ContinuousOn

/-!
# The norm of the differential of a Sobolev map between manifolds

Let `M` and `N` carry families of norms `ν x` on `T_xM` and `ν' y` on `T_yN`, and let
`Df x : T_xM →L[ℝ] T_{f x}N` be a family of linear maps along `f : M → N`, such as a weak
differential of a Sobolev map. The function `TauCeti.mfderivNorm ν ν' f Df`, written `‖Df‖` below,
is `x ↦ ‖Df x‖`, the operator norm for `ν x` and `ν' (f x)`. This file proves that it is measurable
and characterizes the Sobolev maps `W^{1,p}_loc(M, N)` by it. The norms are required to be
compatible continuous tangent norms (`TauCeti.IsContinuousTangentNorm`); they need not come from an
inner product, and `N` may be modelled on a Banach space.

## Main results

* `TauCeti.IsChartMeasurableMFDeriv.isChartAEMeasurableMap_mfderivNorm` and
  `TauCeti.IsChartMeasurableMFDeriv.aestronglyMeasurable_mfderivNorm`: for continuous `f` and a
  chart measurable family `Df`, in particular for a weak differential, `‖Df‖` is chart
  almost-everywhere measurable, and almost everywhere strongly measurable for every positive
  continuous density measure.
* `TauCeti.HasWeakMFDerivMap.mfderivNorm_ae_eq`: `‖Df‖` does not depend on the choice of the weak
  differential, almost everywhere.
* `TauCeti.isSobolevMap_iff_memLpLocM_mfderivNorm`: **the `Lᵖ` characterization.** A continuous map
  with a weak differential `Df` is in `W^{1,p}_loc(M, N)` exactly when `‖Df‖` is locally `Lᵖ`. In
  particular the condition on `‖Df‖` does not depend on the tangent norms.
  The hypothesis says that `f` is in `W^{1,1}_loc(M, N)`, a weak differential being locally
  integrable in charts. `TauCeti.isSobolevMap_iff_exists_memLpLocM_mfderivNorm` is the version in
  which the weak differential is part of the condition.

## Implementation notes

In charts at `x₀` and `y₀`, `‖Df‖` is the operator norm of the chart expression of `Df` for the
norms `ν` and `ν'` read in the tangent trivializations at `x₀` and `y₀`. That operator norm depends
continuously on the point and on the linear map jointly (`Seminorm.tendsto_opNorm`), which gives
measurability although neither `Df` nor its coefficients are continuous; and near a point it is
comparable with the norm of the chart expression.

## References

* S. Heikkilä and P. Pankka, *De Rham algebras of closed quasiregularly elliptic manifolds
  are Euclidean*, §1.
* A. Convent, J. Van Schaftingen, *Intrinsic colocal weak derivatives and Sobolev spaces between
  manifolds*, Ann. Sc. Norm. Super. Pisa Cl. Sci. (5) 16 (2016), §1.1 and Definition 2.1.
-/

public section

open Bundle Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Manifold Topology

namespace TauCeti

variable {E H M E' H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] {f : M → N}
  {Df Df' : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x)}
  {ν : ∀ x : M, Seminorm ℝ (TangentSpace I x)} {ν' : ∀ y : N, Seminorm ℝ (TangentSpace J y)}

section Measure

variable [MeasureSpace E] [BorelSpace E] [IsManifold I 1 M] [IsManifold J 1 N]

/-- **Measurability.** For a continuous map `f` and a chart measurable family `Df` along `f`, the
function `‖Df‖` is chart almost-everywhere measurable. -/
theorem IsChartMeasurableMFDeriv.isChartAEMeasurableMap_mfderivNorm
    [SecondCountableTopology E] [I.Boundaryless]
    (hDf : IsChartMeasurableMFDeriv I J f Df) (hf : Continuous f)
    (hν : IsContinuousTangentNorm I M ν) (hν' : IsContinuousTangentNorm J N ν') :
    IsChartAEMeasurableMap I (mfderivNorm ν ν' f Df) := by
  refine isChartAEMeasurableMap_iff.2 fun x₀ ↦ AEStronglyMeasurable.aemeasurable ?_
  -- On the part of the chart target that `f` maps into the chart source at `y₀`, `‖Df‖` is a
  -- continuous function of the point and of the chart expression of `Df`.
  have hpart (y₀ : N) : AEStronglyMeasurable (mfderivNorm ν ν' f Df ∘ (extChartAt I x₀).symm)
      (volume.restrict (chartPreimageDomain I J x₀ y₀ f)) := by
    have hΩ := (isOpen_chartPreimageDomain (I := I) (J := J) hf x₀ y₀).measurableSet
    have hcont : ContinuousOn (fun q : E × (E →L[ℝ] E') ↦
        (chartNorm ν x₀ ((extChartAt I x₀).symm q.1)).opNorm
          (chartNorm ν' y₀ (f ((extChartAt I x₀).symm q.1))) q.2.toLinearMap)
        (chartPreimageDomain I J x₀ y₀ f ×ˢ univ) := by
      rintro ⟨y, T⟩ ⟨hy, -⟩
      have hy' := symm_mem_chartAt_source_of_mem_chartPreimageDomain hy
      have hg : Tendsto (fun q : E × (E →L[ℝ] E') ↦ (extChartAt I x₀).symm q.1)
          (𝓝[chartPreimageDomain I J x₀ y₀ f ×ˢ univ] (y, T)) (𝓝 ((extChartAt I x₀).symm y)) :=
        ((continuousAt_extChartAt_symm'' (mem_chartPreimageDomain.1 hy).1).comp
          (f := (Prod.fst : E × (E →L[ℝ] E') → E)) (x := (y, T)) continuousAt_fst).mono_left
          nhdsWithin_le_nhds
      exact tendsto_opNorm_chartNorm hν hν' hy'.1 hy'.2 hg ((hf.tendsto _).comp hg)
        (continuousAt_snd.mono_left nhdsWithin_le_nhds)
    refine (hcont.comp_aestronglyMeasurable
      (aestronglyMeasurable_id.prodMk (isChartMeasurableMFDeriv_iff.1 hDf x₀ y₀))
      (ae_restrict_of_forall_mem hΩ fun y hy ↦ ⟨hy, mem_univ _⟩)).congr
      (ae_restrict_of_forall_mem hΩ fun y hy ↦ ?_)
    exact (mfderivNorm_extChartAt_symm hy).symm
  -- Countably many such parts cover the chart target.
  obtain ⟨t, -, ht, hcover⟩ := countable_cover_nhdsWithin
    (f := fun y ↦ chartPreimageDomain I J x₀ (f ((extChartAt I x₀).symm y)) f)
    (s := (extChartAt I x₀).target) fun y hy ↦ mem_nhdsWithin_of_mem_nhds <|
      (isOpen_chartPreimageDomain hf x₀ _).mem_nhds
        (mem_chartPreimageDomain.2 ⟨hy, mem_extChartAt_source _⟩)
  have := ht.to_subtype
  rw [biUnion_eq_iUnion] at hcover
  exact (AEStronglyMeasurable.iUnion fun y : t ↦ hpart _).mono_set hcover

section Haar

variable [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure]

/-- The norm of a weak differential does not depend, almost everywhere, on the choice of the weak
differential. -/
theorem HasWeakMFDerivMap.mfderivNorm_ae_eq (h : HasWeakMFDerivMap I J f Df)
    (h' : HasWeakMFDerivMap I J f Df') (hf : Continuous f) :
    mfderivNorm ν ν' f Df =ᶠ[Manifold.ae I M] mfderivNorm ν ν' f Df' := by
  filter_upwards [h.ae_eq hf h'] with x hx
  rw [mfderivNorm_apply, mfderivNorm_apply, hx]

variable [I.Boundaryless]

/-- **Measurability for density measures.** For a continuous map `f` and a chart measurable family
`Df` along `f`, the function `‖Df‖` is almost everywhere strongly measurable for every positive
continuous density measure on a Lindelöf manifold. -/
theorem IsChartMeasurableMFDeriv.aestronglyMeasurable_mfderivNorm [LindelofSpace M]
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} (hμ : IsPositiveDensityMeasure I μ)
    (hDf : IsChartMeasurableMFDeriv I J f Df) (hf : Continuous f)
    (hν : IsContinuousTangentNorm I M ν) (hν' : IsContinuousTangentNorm J N ν') :
    AEStronglyMeasurable (mfderivNorm ν ν' f Df) μ :=
  hμ.isChartAEMeasurableMap_iff_aestronglyMeasurable.1
    (hDf.isChartAEMeasurableMap_mfderivNorm hf hν hν')

variable [J.Boundaryless] {p : ℝ≥0∞}

/-- **The `Lᵖ` characterization of Sobolev maps.** Let `Df` be a weak differential of the continuous
map `f`, so that `f` is in `W^{1,1}_loc(M, N)`. Then `f` is in `W^{1,p}_loc(M, N)` exactly when
`‖Df‖` is locally `Lᵖ` on `M`, for any compatible continuous tangent norms on `M` and `N`. -/
theorem isSobolevMap_iff_memLpLocM_mfderivNorm (hf : Continuous f)
    (hDf : HasWeakMFDerivMap I J f Df) (hν : IsContinuousTangentNorm I M ν)
    (hν' : IsContinuousTangentNorm J N ν') :
    IsSobolevMap I J p f ↔ MemLpLocM I p (mfderivNorm ν ν' f Df) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨a⟩⟩
  · exact iff_of_true (isSobolevMap_iff.2 ⟨hf, isEmptyElim⟩) (memLpLocM_iff.2 isEmptyElim)
  -- A weak derivative has a complete codomain.
  have := (hasWeakMFDerivMap_iff.1 hDf a).completeSpace
  have hmeas := hDf.isChartMeasurableMFDeriv hf
  have hloc := fun x₀ y₀ y ↦ exists_isOpen_bounds_mfderivNorm (Df := Df) (x₀ := x₀) (y₀ := y₀)
    (y := y) hν hν' hf
  refine ⟨fun hS ↦ memLpLocM_iff.2 fun x₀ ↦ memLpLoc_iff_locally.2 fun y hy ↦ ?_,
    fun hL ↦ isSobolevMap_iff.2 ⟨hf, fun x₀ ↦ (memW1pLoc_iff (μ := volume)).2
      ⟨?_, _, hasWeakMFDerivMap_iff.1 hDf x₀, ?_⟩⟩⟩
  · set y₀ := f ((extChartAt I x₀).symm y)
    obtain ⟨V, hVΩ, hVo, hyV, c, -, C, hb⟩ := hloc x₀ y₀ y
      (mem_chartPreimageDomain.2 ⟨hy, mem_extChartAt_source _⟩)
    refine ⟨V, mem_nhdsWithin_of_mem_nhds (hVo.mem_nhds hyV), ?_⟩
    have hT : MemLpLoc p V (chartTangentHom I J (chartAt H x₀) (chartAt H' y₀) f Df) :=
      (hS.memLpLoc_chartTangentHom hDf (IsManifold.chart_mem_maximalAtlas x₀)
        (IsManifold.chart_mem_maximalAtlas y₀)).mono_set <| interior_maximal (fun z hz ↦
          ⟨(mem_chartPreimageDomain.1 (hVΩ hz)).1,
            (symm_mem_chartAt_source_of_mem_chartPreimageDomain (hVΩ hz)).2⟩) hVo
    have hN := (isChartAEMeasurableMap_iff.1
      (hmeas.isChartAEMeasurableMap_mfderivNorm hf hν hν') x₀).aestronglyMeasurable
    refine (hT.const_smul C).of_le
      (hN.mono_set fun z hz ↦ (mem_chartPreimageDomain.1 (hVΩ hz)).1)
      (ae_restrict_of_forall_mem hVo.measurableSet fun z hz ↦ ?_)
    rw [Function.comp_apply, Real.norm_of_nonneg (mfderivNorm_nonneg _), Pi.smul_apply, norm_smul]
    exact (hb z hz).2.trans (by gcongr; exact Real.le_norm_self C)
  · -- A continuous representative is locally `Lᵖ`.
    refine ContinuousOn.memLpLoc ((hf.continuousOn.extend_comp_extend_symm (s := univ)
      (chartAt H x₀) (chartAt H' (f x₀))).mono fun y hy ↦ ?_)
    have hy' := chartDomain_subset hy
    exact ⟨hy'.1, mem_univ _, by rw [← extChartAt_source (I := J)]; exact hy'.2⟩
  · refine memLpLoc_iff_locally.2 fun y hy ↦ ?_
    obtain ⟨V, hVΩ, hVo, hyV, c, hc, C, hb⟩ := hloc x₀ (f x₀) y
      (mem_chartPreimageDomain.2 (chartDomain_subset hy))
    refine ⟨V, mem_nhdsWithin_of_mem_nhds (hVo.mem_nhds hyV), ?_⟩
    refine (((memLpLocM_iff.1 hL x₀).mono_set fun z hz ↦
      (mem_chartPreimageDomain.1 (hVΩ hz)).1).const_smul c⁻¹).of_le
      ((isChartMeasurableMFDeriv_iff.1 hmeas x₀ (f x₀)).mono_set hVΩ)
      (ae_restrict_of_forall_mem hVo.measurableSet fun z hz ↦ ?_)
    rw [Pi.smul_apply, norm_smul, Function.comp_apply, Real.norm_of_nonneg (mfderivNorm_nonneg _),
      Real.norm_of_nonneg (by positivity), le_inv_mul_iff₀ hc]
    exact (hb z hz).1

/-- For a map in `W^{1,p}_loc(M, N)`, the norm of every weak differential is locally `Lᵖ`. -/
theorem IsSobolevMap.memLpLocM_mfderivNorm (hf : IsSobolevMap I J p f)
    (hDf : HasWeakMFDerivMap I J f Df) (hν : IsContinuousTangentNorm I M ν)
    (hν' : IsContinuousTangentNorm J N ν') : MemLpLocM I p (mfderivNorm ν ν' f Df) :=
  (isSobolevMap_iff_memLpLocM_mfderivNorm hf.continuous hDf hν hν').1 hf

/-- On a second-countable manifold, `f` is in `W^{1,p}_loc(M, N)` exactly when it is continuous and
has a weak differential whose norm is locally `Lᵖ`. -/
theorem isSobolevMap_iff_exists_memLpLocM_mfderivNorm [SecondCountableTopology M]
    (hν : IsContinuousTangentNorm I M ν) (hν' : IsContinuousTangentNorm J N ν') :
    IsSobolevMap I J p f ↔ Continuous f ∧
      ∃ Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x),
        HasWeakMFDerivMap I J f Df ∧ MemLpLocM I p (mfderivNorm ν ν' f Df) := by
  refine ⟨fun hf ↦ ⟨hf.continuous, ?_⟩, fun ⟨hf, _, h, hL⟩ ↦
    (isSobolevMap_iff_memLpLocM_mfderivNorm hf h hν hν').2 hL⟩
  rcases isEmpty_or_nonempty M with hM | ⟨⟨a⟩⟩
  · exact ⟨isEmptyElim, hasWeakMFDerivMap_iff.2 isEmptyElim, memLpLocM_iff.2 isEmptyElim⟩
  have := (hf.memW1pLoc a).completeSpace
  exact hf.exists_hasWeakMFDerivMap.imp fun _ h ↦ ⟨h, hf.memLpLocM_mfderivNorm h hν hν'⟩

end Haar

end Measure

end TauCeti
