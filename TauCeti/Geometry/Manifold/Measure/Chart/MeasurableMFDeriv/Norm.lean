/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Measure.AEMeasurableMap
public import TauCeti.Geometry.Manifold.Measure.Chart.MeasurableMFDeriv
public import TauCeti.Geometry.Manifold.Measure.PositiveDensity
public import TauCeti.Geometry.Manifold.MFDeriv.Norm
import TauCeti.Geometry.Manifold.Measure.AEMeasurableMap.Density
import TauCeti.MeasureTheory.Function.StronglyMeasurable.ContinuousOn

/-!
# Measurability of the norm of a family of differentials

Let `M` and `N` carry compatible continuous tangent norms `ν` and `ν'`
(`TauCeti.IsContinuousTangentNorm`), let `f : M → N` be continuous, and let
`Df x : T_xM →L[ℝ] T_{f x}N` be a chart measurable family along `f`
(`TauCeti.IsChartMeasurableMFDeriv`), such as a weak differential of a Sobolev map. The function
`TauCeti.mfderivNorm ν ν' f Df`, written `‖Df‖` below, is `x ↦ ‖Df x‖`, the operator norm for `ν x`
and `ν' (f x)`. This file proves that it is measurable. The model of `M` is assumed to be
boundaryless.

* `TauCeti.IsChartMeasurableMFDeriv.isChartAEMeasurableMap_mfderivNorm`: when the model of `M` is
  second countable, `‖Df‖` is chart almost-everywhere measurable.
* `TauCeti.IsChartMeasurableMFDeriv.aestronglyMeasurable_mfderivNorm`: on a Lindelöf manifold with
  finite-dimensional model, `‖Df‖` is almost everywhere strongly measurable for every positive
  continuous density measure.

In charts, `‖Df‖` is the operator norm of the chart expression of `Df` for the norms read in the
tangent trivializations. That operator norm depends continuously on the point and on the linear map
jointly (`TauCeti.tendsto_opNorm_chartNorm`), which gives measurability although neither `Df` nor
its coefficients are continuous.

## References

* S. Heikkilä and P. Pankka, *De Rham algebras of closed quasiregularly elliptic manifolds
  are Euclidean*, §1.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped Manifold Topology

namespace TauCeti

variable {E H M E' H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] {f : M → N}
  {Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x)}
  {ν : ∀ x : M, Seminorm ℝ (TangentSpace I x)} {ν' : ∀ y : N, Seminorm ℝ (TangentSpace J y)}

variable [MeasureSpace E] [BorelSpace E] [IsManifold I 1 M] [IsManifold J 1 N] [I.Boundaryless]

/-- **Measurability.** For a continuous map `f` and a chart measurable family `Df` along `f`, the
function `‖Df‖` is chart almost-everywhere measurable. -/
theorem IsChartMeasurableMFDeriv.isChartAEMeasurableMap_mfderivNorm
    [SecondCountableTopology E] (hDf : IsChartMeasurableMFDeriv I J f Df) (hf : Continuous f)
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

/-- **Measurability for density measures.** For a continuous map `f` and a chart measurable family
`Df` along `f`, the function `‖Df‖` is almost everywhere strongly measurable for every positive
continuous density measure on a Lindelöf manifold with boundaryless finite-dimensional model. -/
theorem IsChartMeasurableMFDeriv.aestronglyMeasurable_mfderivNorm
    [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure] [LindelofSpace M]
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} (hμ : IsPositiveDensityMeasure I μ)
    (hDf : IsChartMeasurableMFDeriv I J f Df) (hf : Continuous f)
    (hν : IsContinuousTangentNorm I M ν) (hν' : IsContinuousTangentNorm J N ν') :
    AEStronglyMeasurable (mfderivNorm ν ν' f Df) μ :=
  hμ.isChartAEMeasurableMap_iff_aestronglyMeasurable.1
    (hDf.isChartAEMeasurableMap_mfderivNorm hf hν hν')

end TauCeti
