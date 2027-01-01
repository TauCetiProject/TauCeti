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
import TauCeti.Geometry.Manifold.Measure.Chart.PreimageDomain
import TauCeti.MeasureTheory.Function.StronglyMeasurable.ContinuousOn

/-!
# Measurability of the norm of a family of differentials

Let `M` and `N` carry compatible continuous tangent norms `ν` and `ν'`
(`TauCeti.IsContinuousTangentNorm`), let `f : M → N` be a map, and let `Df x : T_xM →L[ℝ] T_{f x}N`
be a chart measurable family along `f` (`TauCeti.IsChartMeasurableMFDeriv`), such as a weak
differential of a Sobolev map or a colocal weak differential. The function
`TauCeti.mfderivNorm ν ν' f Df`, written `‖Df‖` below, is `x ↦ ‖Df x‖`, the operator norm for `ν x`
and `ν' (f x)`. This file proves that it is measurable. The models may have boundary.

* `TauCeti.IsChartMeasurableMFDeriv.isChartAEMeasurableMap_mfderivNorm`: when `f` is continuous and
  the model of `M` is second countable, `‖Df‖` is chart almost-everywhere measurable.
* `TauCeti.IsChartMeasurableMFDeriv.isChartAEMeasurableMap_mfderivNorm_of_isChartAEMeasurableMap`:
  the same for a map `f` that is only chart almost-everywhere measurable, when `N` is second
  countable and pseudo-metrizable.
* `TauCeti.IsChartMeasurableMFDeriv.aestronglyMeasurable_mfderivNorm`: when `f` is continuous and
  `M` is Lindelöf with finite-dimensional model, `‖Df‖` is almost everywhere strongly measurable for
  every positive continuous density measure.

In charts, `‖Df‖` is the operator norm of the chart expression of `Df` for the norms read in the
tangent trivializations. That operator norm depends continuously on the points and on the linear map
jointly (`TauCeti.tendsto_opNorm_chartNorm`), which gives measurability although neither `Df` nor
its coefficients are continuous.

## References

* S. Heikkilä and P. Pankka, *De Rham algebras of closed quasiregularly elliptic manifolds
  are Euclidean*, §1.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped Manifold

namespace TauCeti

variable {E H M E' H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] {f : M → N}
  {Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x)}
  {ν : ∀ x : M, Seminorm ℝ (TangentSpace I x)} {ν' : ∀ y : N, Seminorm ℝ (TangentSpace J y)}

variable [MeasureSpace E] [BorelSpace E] [IsManifold I 1 M] [IsManifold J 1 N]

/-- **Measurability.** For a continuous map `f` and a chart measurable family `Df` along `f`, the
function `‖Df‖` is chart almost-everywhere measurable. -/
theorem IsChartMeasurableMFDeriv.isChartAEMeasurableMap_mfderivNorm
    [SecondCountableTopology E] (hDf : IsChartMeasurableMFDeriv I J f Df) (hf : Continuous f)
    (hν : IsContinuousTangentNorm I M ν) (hν' : IsContinuousTangentNorm J N ν') :
    IsChartAEMeasurableMap I (mfderivNorm ν ν' f Df) := by
  refine isChartAEMeasurableMap_iff.2 fun x₀ ↦ AEStronglyMeasurable.aemeasurable <|
    aestronglyMeasurable_extChartAt_target_of_forall_chartPreimageDomain hf (J := J) fun y₀ ↦ ?_
  -- On the part of the chart target that `f` maps into the chart source at `y₀`, `‖Df‖` is a
  -- continuous function of the point and of the chart expression of `Df`.
  have hΩ := measurableSet_chartPreimageDomain (I := I) (J := J) hf x₀ y₀
  refine (((continuousOn_extChartAt_symm x₀).mono fun _ hy ↦
    (mem_chartPreimageDomain.1 hy).1).aestronglyMeasurable_comp₂ hΩ
      (G := fun x (T : E →L[ℝ] E') ↦
        (chartNorm ν x₀ x).opNorm (chartNorm ν' y₀ (f x)) T.toLinearMap)
      (fun y hy T ↦ ?_) (isChartMeasurableMFDeriv_iff.1 hDf x₀ y₀)).congr
    (ae_restrict_of_forall_mem hΩ fun y hy ↦ (mfderivNorm_extChartAt_symm hy).symm)
  have hy' := symm_mem_chartAt_source_of_mem_chartPreimageDomain hy
  exact tendsto_opNorm_chartNorm hν hν' hy'.1 hy'.2 (continuous_fst.tendsto (_, T))
    ((hf.comp continuous_fst).tendsto (_, T)) (continuous_snd.tendsto (_, T))

/-- **Measurability along a measurable map.** Let `f` be chart almost-everywhere measurable, with
values in a second countable pseudo-metrizable manifold, and let `Df` be a chart measurable family
along `f`. Then `‖Df‖` is chart almost-everywhere measurable, although `f` need not be
continuous. -/
theorem IsChartMeasurableMFDeriv.isChartAEMeasurableMap_mfderivNorm_of_isChartAEMeasurableMap
    [SecondCountableTopology E] [SecondCountableTopology N] [PseudoMetrizableSpace N]
    [MeasurableSpace N] [OpensMeasurableSpace N] (hDf : IsChartMeasurableMFDeriv I J f Df)
    (hf : IsChartAEMeasurableMap I f) (hν : IsContinuousTangentNorm I M ν)
    (hν' : IsContinuousTangentNorm J N ν') :
    IsChartAEMeasurableMap I (mfderivNorm ν ν' f Df) := by
  refine isChartAEMeasurableMap_iff.2 fun x₀ ↦ AEStronglyMeasurable.aemeasurable ?_
  have hfm := (isChartAEMeasurableMap_iff.1 hf x₀).aestronglyMeasurable
  -- Countably many chart sources cover `N`, so countably many of the sets on which the chart
  -- expressions of `Df` are read cover the chart target.
  obtain ⟨t, ht, hcover⟩ :=
    TopologicalSpace.countable_cover_nhds fun y : N ↦ extChartAt_source_mem_nhds (I := J) y
  have := ht.to_subtype
  have hpiece (y₀ : t) : AEStronglyMeasurable (mfderivNorm ν ν' f Df ∘ (extChartAt I x₀).symm)
      (volume.restrict (chartPreimageDomain I J x₀ (y₀ : N) f)) := by
    have hΩ : NullMeasurableSet (chartPreimageDomain I J x₀ (y₀ : N) f) volume := by
      have h := hf.nullMeasurableSet_extChartAt_target_inter_preimage x₀
        (isOpen_extChartAt_source (I := J) (y₀ : N)).measurableSet
      convert h using 1
      ext y
      rw [mem_chartPreimageDomain, mem_inter_iff, mem_preimage, mem_preimage]
    -- There `‖Df‖` is a continuous function of the point, of its image under `f` and of the chart
    -- expression of `Df`.
    have hG : ContinuousOn (fun q : E × N × (E →L[ℝ] E') ↦
        (chartNorm ν x₀ ((extChartAt I x₀).symm q.1)).opNorm (chartNorm ν' (y₀ : N) q.2.1)
          q.2.2.toLinearMap)
        ((extChartAt I x₀).target ×ˢ (extChartAt J (y₀ : N)).source ×ˢ univ) := by
      rintro ⟨y, z, T⟩ ⟨hy, hz, -⟩
      have hz' : z ∈ (chartAt H' (y₀ : N)).source := by simpa only [extChartAt_source] using hz
      have hfst : ContinuousOn (fun q : E × N × (E →L[ℝ] E') ↦ (extChartAt I x₀).symm q.1)
          ((extChartAt I x₀).target ×ˢ (extChartAt J (y₀ : N)).source ×ˢ univ) :=
        (continuousOn_extChartAt_symm x₀).comp continuousOn_fst fun _ hq ↦ hq.1
      exact tendsto_opNorm_chartNorm hν hν' (extChartAt_symm_mem_chart_source hy) hz'
        (hfst (y, z, T) ⟨hy, hz, mem_univ T⟩) continuous_snd.fst.continuousWithinAt.tendsto
        continuous_snd.snd.continuousWithinAt.tendsto
    refine (hG.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk
      ((hfm.mono_set fun _ hy ↦ (mem_chartPreimageDomain.1 hy).1).prodMk
        (isChartMeasurableMFDeriv_iff.1 hDf x₀ y₀))) ?_).congr ?_
    · exact (ae_restrict_iff'₀ hΩ).2 (.of_forall fun y hy ↦
        ⟨(mem_chartPreimageDomain.1 hy).1, (mem_chartPreimageDomain.1 hy).2, mem_univ _⟩)
    · exact (ae_restrict_iff'₀ hΩ).2 (.of_forall fun y hy ↦ (mfderivNorm_extChartAt_symm hy).symm)
  refine (AEStronglyMeasurable.iUnion hpiece).mono_set fun y hy ↦ ?_
  obtain ⟨y₀, hy₀, hyy₀⟩ := mem_iUnion₂.1 (hcover.ge (mem_univ (f ((extChartAt I x₀).symm y))))
  exact mem_iUnion.2 ⟨⟨y₀, hy₀⟩, mem_chartPreimageDomain.2 ⟨hy, hyy₀⟩⟩

/-- **Measurability for density measures.** For a continuous map `f` and a chart measurable family
`Df` along `f`, the function `‖Df‖` is almost everywhere strongly measurable for every positive
continuous density measure on a Lindelöf manifold with finite-dimensional model. -/
theorem IsChartMeasurableMFDeriv.aestronglyMeasurable_mfderivNorm
    [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure] [LindelofSpace M]
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} (hμ : IsPositiveDensityMeasure I μ)
    (hDf : IsChartMeasurableMFDeriv I J f Df) (hf : Continuous f)
    (hν : IsContinuousTangentNorm I M ν) (hν' : IsContinuousTangentNorm J N ν') :
    AEStronglyMeasurable (mfderivNorm ν ν' f Df) μ :=
  hμ.isChartAEMeasurableMap_iff_aestronglyMeasurable.1
    (hDf.isChartAEMeasurableMap_mfderivNorm hf hν hν')

end TauCeti
