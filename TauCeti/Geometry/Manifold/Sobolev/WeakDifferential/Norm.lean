/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Measure.Chart.MeasurableMFDeriv
public import TauCeti.Geometry.Manifold.Measure.MemLpLoc
public import TauCeti.Geometry.Manifold.MFDeriv.Norm
public import TauCeti.Geometry.Manifold.Sobolev.FirstOrder
public import TauCeti.Geometry.Manifold.Sobolev.WeakDifferential
import TauCeti.Geometry.Manifold.MFDeriv.Norm.Comparison
import TauCeti.Geometry.Manifold.Sobolev.WeakDifferential.Atlas

/-!
# The norm of the weak differential of a function on a manifold

Let `u : M → F` be a function on a manifold with values in a normed space `F`, continuous or not,
and let `Du x : T_xM →L[ℝ] F` be a family of linear maps, such as a weak differential of `u`. For
compatible continuous tangent norms `ν` on `M` (`TauCeti.IsContinuousTangentNorm`), the function
`x ↦ ‖Du x‖`, the operator norm for `ν x` and the norm of `F`, is
`TauCeti.mfderivNorm ν (fun _ ↦ normSeminorm ℝ F) u Du`.

* `TauCeti.isChartMeasurableMFDeriv_iff_chartWeakMFDeriv`: chart measurability of `Du` along `u` is
  almost everywhere strong measurability of the expressions of `Du` in the charts of `M`.
* `TauCeti.memLpLocM_mfderivNorm_iff_forall_memLpLoc_chartWeakMFDeriv`: `‖Du‖` is locally `Lᵖ`
  exactly when these expressions are.
* `TauCeti.HasWeakMFDerivFun.memW1pLocM_iff_memLpLocM_mfderivNorm`: a function with a weak
  differential `Du` is in `W^{1,p}_loc(M; F)` exactly when `u` and `‖Du‖` are locally `Lᵖ`. For
  continuous maps between manifolds the corresponding statement is
  `TauCeti.isSobolevMap_iff_memLpLocM_mfderivNorm`.
-/

public section

open MeasureTheory Set
open scoped ENNReal Manifold

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {u : M → F}
  {Du : (x : M) → TangentSpace I x →L[ℝ] F} [I.Boundaryless]

omit [MeasureSpace E] [I.Boundaryless] in
/-- A map into a normed space sends the whole target of a source chart into the chart of the normed
space. -/
private theorem chartPreimageDomain_modelWithCornersSelf (u : M → F) (x₀ : M)
    (y₀ : F) : chartPreimageDomain I 𝓘(ℝ, F) x₀ y₀ u = (extChartAt I x₀).target :=
  ext fun y ↦ by simp

omit [MeasureSpace E] in
/-- The coefficients of `Du` in a source chart and the chart of a normed space are the expression of
`Du` in the source chart. -/
private theorem chartTangentHom_eq_chartWeakMFDeriv (u : M → F)
    (Du : (x : M) → TangentSpace I x →L[ℝ] F) (x₀ : M) (y₀ : F) :
    chartTangentHom I 𝓘(ℝ, F) (chartAt H x₀) (chartAt F y₀) u Du =
      chartWeakMFDeriv I (chartAt H x₀) Du := by
  rw [chartAt_self_eq]
  exact funext fun y ↦ (chartWeakMFDeriv_eq_chartTangentHom u (chartAt H x₀) y).symm

/-- For a function into a normed space, a family `Du` is chart measurable exactly when its
expression in every preferred chart is almost everywhere strongly measurable on the chart
target. -/
theorem isChartMeasurableMFDeriv_iff_chartWeakMFDeriv :
    IsChartMeasurableMFDeriv I 𝓘(ℝ, F) u Du ↔ ∀ x : M, AEStronglyMeasurable
      (chartWeakMFDeriv I (chartAt H x) Du) (volume.restrict (extChartAt I x).target) := by
  refine isChartMeasurableMFDeriv_iff.trans (forall_congr' fun x ↦ ?_)
  refine (forall_congr' fun y ↦ ?_).trans (forall_const F)
  rw [chartPreimageDomain_modelWithCornersSelf, chartTangentHom_eq_chartWeakMFDeriv]

variable [BorelSpace E] [IsManifold I 1 M] {p : ℝ≥0∞}
  {ν : ∀ x : M, Seminorm ℝ (TangentSpace I x)}

/-- **The `Lᵖ` condition in charts.** For a chart measurable family `Du x : T_xM →L[ℝ] F`, the norm
`‖Du‖` is locally `Lᵖ` exactly when the expression of `Du` in every preferred chart is. The function
`u` need not be continuous. -/
theorem memLpLocM_mfderivNorm_iff_forall_memLpLoc_chartWeakMFDeriv [SecondCountableTopology E]
    (hν : IsContinuousTangentNorm I M ν) (hDu : IsChartMeasurableMFDeriv I 𝓘(ℝ, F) u Du) :
    MemLpLocM I p (mfderivNorm (J := 𝓘(ℝ, F)) ν (fun _ ↦ normSeminorm ℝ F) u Du) ↔
      ∀ x : M, MemLpLoc p (extChartAt I x).target (chartWeakMFDeriv I (chartAt H x) Du) := by
  -- Neither side sees `u`, since the tangent norm of `F` is constant: replace `u` by `0`.
  have hnorm : mfderivNorm (J := 𝓘(ℝ, F)) ν (fun _ ↦ normSeminorm ℝ F) u Du =
      mfderivNorm (J := 𝓘(ℝ, F)) ν (fun _ ↦ normSeminorm ℝ F) (fun _ ↦ (0 : F)) Du := by
    funext x
    exact (mfderivNorm_apply (I := I) (J := 𝓘(ℝ, F)) (ν := ν) (ν' := fun _ ↦ normSeminorm ℝ F)
      (f := u) (Df := Du) x).trans (mfderivNorm_apply (I := I) (J := 𝓘(ℝ, F)) (ν := ν)
        (ν' := fun _ ↦ normSeminorm ℝ F) (f := fun _ ↦ (0 : F)) (Df := Du) x).symm
  rw [hnorm, memLpLocM_mfderivNorm_iff_forall_memLpLoc_chartTangentHom hν
    (isContinuousTangentNorm_modelSpace F) (isChartMeasurableMFDeriv_iff_chartWeakMFDeriv.2
      (isChartMeasurableMFDeriv_iff_chartWeakMFDeriv.1 hDu)) continuous_const]
  refine forall_congr' fun x ↦ (forall_congr' fun y ↦ ?_).trans (forall_const F)
  rw [chartPreimageDomain_modelWithCornersSelf, chartTangentHom_eq_chartWeakMFDeriv]

/-- **The `Lᵖ` characterization of Sobolev functions.** Let `Du` be a weak differential of
`u : M → F`, so that `u` is in `W^{1,1}_loc(M; F)`. Then `u` is in `W^{1,p}_loc(M; F)` exactly when
`u` and `‖Du‖` are locally `Lᵖ`. The function `u` need not be continuous. -/
theorem HasWeakMFDerivFun.memW1pLocM_iff_memLpLocM_mfderivNorm [FiniteDimensional ℝ E]
    [(volume : Measure E).IsAddHaarMeasure] (hDu : HasWeakMFDerivFun I u Du)
    (hν : IsContinuousTangentNorm I M ν) :
    MemW1pLocM I p u ↔ MemLpLocM I p u ∧
      MemLpLocM I p (mfderivNorm (J := 𝓘(ℝ, F)) ν (fun _ ↦ normSeminorm ℝ F) u Du) := by
  have hweak := hasWeakMFDerivFun_iff_of_boundaryless.1 hDu
  rw [memLpLocM_mfderivNorm_iff_forall_memLpLoc_chartWeakMFDeriv hν
    (isChartMeasurableMFDeriv_iff_chartWeakMFDeriv.2 fun x ↦
      (hweak x).locallyIntegrableOn_deriv.aestronglyMeasurable)]
  exact ⟨fun h ↦ ⟨h.memLpLocM, fun x ↦
      -- A weak derivative has a complete codomain.
      have := (hweak x).completeSpace
      h.memLpLoc_chartWeakMFDeriv hDu (IsManifold.chart_mem_maximalAtlas x)⟩,
    fun ⟨hu, hL⟩ ↦ memW1pLocM_iff_of_boundaryless.2 fun x ↦ (memW1pLoc_iff (μ := volume)).2
      ⟨memLpLocM_iff.1 hu x, _, hweak x, hL x⟩⟩

end TauCeti
