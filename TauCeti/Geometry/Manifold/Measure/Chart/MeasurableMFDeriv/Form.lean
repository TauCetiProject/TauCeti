/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Measure.Chart.MeasurableMFDeriv
public import TauCeti.Geometry.Manifold.Measure.DifferentialForm
import TauCeti.Analysis.Normed.Module.Alternating.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Along.Continuity
import TauCeti.Geometry.Manifold.Measure.Chart.PreimageDomain

/-!
# Measurability of the pullback of a form along a family of differentials

Let `f : M → N` be a continuous map of manifolds, `Df x : T_xM →L[ℝ] T_{f x}N` a chart measurable
family along `f` (`TauCeti.IsChartMeasurableMFDeriv`), such as a weak differential of a Sobolev map,
and `ω` a continuous form on `N`. The pullback `TauCeti.RoughForm.pullbackAlong f Df ω` is chart
measurable (`TauCeti.IsChartMeasurableMFDeriv.isChartMeasurableForm_pullbackAlong`): in charts it is
a continuous function of the coefficient of `ω` at the image point and of the coefficient of `Df`.
The model of `M` is assumed to be boundaryless.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped Manifold

namespace TauCeti

variable {E H M E' H' N F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : M → N}
  {Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x)} {k : ℕ}

variable [MeasureSpace E] [BorelSpace E] [IsManifold J 1 N]

/-- **Measurability.** The pullback of a continuous form along a chart measurable family `Df` of
linear maps along a continuous map `f` is chart measurable. -/
theorem IsChartMeasurableMFDeriv.isChartMeasurableForm_pullbackAlong [SecondCountableTopology E]
    [I.Boundaryless] (hDf : IsChartMeasurableMFDeriv I J f Df) (hf : Continuous f)
    {ω : RoughForm J N F k} (hω : IsSmoothForm J 0 ω) :
    IsChartMeasurableForm I (RoughForm.pullbackAlong f Df ω) := by
  refine isChartMeasurableForm_iff.2 fun x₀ ↦
    aestronglyMeasurable_extChartAt_target_of_forall_chartPreimageDomain hf (J := J) fun y₀ ↦ ?_
  have hΩ := (isOpen_chartPreimageDomain (I := I) (J := J) hf x₀ y₀).measurableSet
  exact ((continuous_fst.compContinuousLinearMap continuous_snd).comp_aestronglyMeasurable
    (((hω.continuousOn_inChartAt_comp hf x₀ y₀).aestronglyMeasurable hΩ).prodMk
      (isChartMeasurableMFDeriv_iff.1 hDf x₀ y₀))).congr
    (ae_restrict_of_forall_mem hΩ fun y hy ↦ (RoughForm.inChartAt_pullbackAlong ω hy).symm)

end TauCeti
