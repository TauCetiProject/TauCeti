/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Current.Boundary
public import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.Chart
import TauCeti.Geometry.Manifold.VectorBundle.Section.ChartLocalization
import TauCeti.Geometry.Manifold.DifferentialForm.Continuity
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity

/-!
# Localized coordinate pullbacks of manifold test forms

A smooth cutoff whose support fits inside the coordinate chart yields a continuous linear
map from manifold test forms into Euclidean test forms supported in a fixed compact set.
At points where the cutoffs agree, the localized forms on overlapping preferred charts
transform covariantly under the derivative of the coordinate change. Near points where the
cutoff is identically one, the localized pullback commutes with the exterior derivative.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, §6.3, for localization
  of test functions and distributions on smooth manifolds.
* G. de Rham, *Variétés différentielles*, Chapter III, for manifold currents on compactly supported
  test forms.
-/

public section

noncomputable section

open Bundle Filter Set TopologicalSpace
open scoped Manifold ContDiff Distributions Topology

namespace TauCeti.TestForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

local notation "A" => (E [⋀^Fin k]→L[ℝ] ℝ)
local notation "V" => (fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ)
local notation "chartFor" => TauCeti.baseSetChart A I V

omit [FiniteDimensional ℝ E] in
private theorem formChart_source (x : M) : (chartFor x).source = (extChartAt I x).source := by
  rw [TauCeti.baseSetChart_source, extChartAt_source,
    FiberBundle.trivializationAt_continuousAlternatingMap_baseSet,
    TangentBundle.trivializationAt_baseSet]
  simp

omit [FiniteDimensional ℝ E] in
private theorem formChart_target (x : M) : (chartFor x).target = (extChartAt I x).target := by
  rw [← (chartFor x).image_source_eq_target, ← (extChartAt I x).image_source_eq_target,
    formChart_source, TauCeti.coe_baseSetChart]

variable (x : M) (ψ : C^∞⟮I, M; ℝ⟯) (L : Compacts E)
  (hL : (L : Set E) ⊆ (extChartAt I x).target)
  (hψ : MapsTo (extChartAt I x) (tsupport ψ) L)

/-- Pull a manifold test form back through the preferred chart and multiply by the cutoff
in chart coordinates. The resulting Euclidean test form is supported in the given compact. -/
def chartPullbackCLM : TestForm I M k →L[ℝ] 𝓓_{L}(E, A) :=
  ((trivializationAt A V x).chartLocalizationCLM (chartFor x)
    (TauCeti.contMDiffOn_baseSetChart_symm V x)
    (TauCeti.baseSetChart_source_subset V x)
    ψ L (by simpa only [formChart_target] using hL)
    (by simpa only [TauCeti.coe_baseSetChart] using hψ)).comp
      (formEquiv (I := I) (M := M) (k := k)).toContinuousLinearMap

/-- On its target, the localized chart pullback is the cutoff times the standard
coordinate expression of the underlying form. -/
theorem chartPullbackCLM_apply_of_mem (η : TestForm I M k) {z : E}
    (hz : z ∈ (extChartAt I x).target) :
    chartPullbackCLM x ψ L hL hψ η z =
      ψ ((extChartAt I x).symm z) •
        RoughForm.inChartAt (I := I) (M := M) (fun y ↦ formEquiv η y) x z := by
  have hz' : z ∈ (chartFor x).target := by rwa [formChart_target]
  have hcoord : (chartFor x).symm z = (extChartAt I x).symm z := by
    have hs := (chartFor x).map_target hz'
    rw [formChart_source] at hs
    have he := TauCeti.extChartAt_baseSetChart_symm V x hz'
    exact ((extChartAt I x).left_inv hs).symm.trans
      (congrArg (extChartAt I x).symm he)
  unfold chartPullbackCLM
  rw [ContinuousLinearMap.comp_apply, Bundle.Trivialization.chartLocalizationCLM_apply,
    Bundle.Trivialization.chartLocalization_apply_of_mem _ _ _ _ _ _ _ _ _ hz',
    hcoord, RoughForm.inChartAt_eq_trivializationAt _ _ hz]
  rfl

/-- The localized chart pullback vanishes outside the chart target. -/
theorem chartPullbackCLM_apply_of_notMem (η : TestForm I M k) {z : E}
    (hz : z ∉ (extChartAt I x).target) :
    chartPullbackCLM x ψ L hL hψ η z = 0 := by
  unfold chartPullbackCLM
  rw [ContinuousLinearMap.comp_apply, Bundle.Trivialization.chartLocalizationCLM_apply]
  exact Bundle.Trivialization.chartLocalization_apply_of_notMem _ _ _ _ _ _ _ _ _
    (by simpa only [formChart_target] using hz)

omit hL hψ in
/-- Simp form of vanishing outside the preferred chart target, with the chart target and map
written in their simplified form. -/
@[simp]
theorem chartPullbackCLM_apply_of_notMem_target
    (hrange : (L : Set E) ⊆ range I)
    (hcompact : (L : Set E) ⊆ I.symm ⁻¹' (chartAt H x).target)
    (hsupport : MapsTo (I ∘ chartAt H x) (tsupport ψ) L)
    (η : TestForm I M k) {z : E}
    (hz : I.symm z ∉ (chartAt H x).target) :
    chartPullbackCLM x ψ L (by simpa [extChartAt] using ⟨hrange, hcompact⟩)
      (by simpa [extChartAt] using hsupport) η z = 0 :=
  chartPullbackCLM_apply_of_notMem _ _ _ _ _ _ (by simpa [extChartAt, I.range_eq_univ] using hz)

/-- Wherever the cutoffs agree in the overlap, the localized expressions transform by
pulling back the second expression through the chart change. -/
theorem chartPullbackCLM_overlap {x' : M} {ψ' : C^∞⟮I, M; ℝ⟯} {L' : Compacts E}
    (hL' : (L' : Set E) ⊆ (extChartAt I x').target)
    (hψ' : MapsTo (extChartAt I x') (tsupport ψ') L')
    (η : TestForm I M k) {z : E} (hz : z ∈ (extChartAt I x).target)
    (hx' : (extChartAt I x).symm z ∈ (extChartAt I x').source)
    (heq : ψ ((extChartAt I x).symm z) = ψ' ((extChartAt I x).symm z)) :
    chartPullbackCLM x ψ L hL hψ η z =
      ContinuousAlternatingMap.compContinuousLinearMap
        (chartPullbackCLM x' ψ' L' hL' hψ' η (extChartAt I x' ((extChartAt I x).symm z)))
        (fderiv ℝ (extChartAt I x' ∘ (extChartAt I x).symm) z) := by
  rw [chartPullbackCLM_apply_of_mem _ _ _ _ _ _ hz,
    chartPullbackCLM_apply_of_mem _ _ _ _ _ _ ((extChartAt I x').map_source hx'),
    (extChartAt I x').left_inv hx', heq]
  let form : RoughForm I M ℝ k := fun y ↦ formEquiv η y
  have h := RoughForm.inChartAt_eq_compContinuousLinearMap form hz hx'
  rw [fderivWithin_of_mem_nhds (by simp [I.range_eq_univ])] at h
  rw [h]
  ext v
  simp only [form, _root_.smul_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]

/-- Near a chart point where the cutoff is identically one, the localized chart pullback commutes
with the exterior derivative: the pullback of `dη` is the flat exterior derivative of the pullback
of `η`. -/
theorem chartPullbackCLM_extDerivCLM_apply [T2Space M] [LindelofSpace M] (η : TestForm I M k)
    {z : E} (hz : z ∈ (extChartAt I x).target)
    (hψz : ∀ᶠ w in 𝓝 z, ψ ((extChartAt I x).symm w) = 1) :
    chartPullbackCLM x ψ L hL hψ (extDerivCLM η) z =
      extDeriv (chartPullbackCLM x ψ L hL hψ η : E → E [⋀^Fin k]→L[ℝ] ℝ) z := by
  let form : RoughForm I M ℝ k := fun y ↦ formEquiv η y
  have hev : (chartPullbackCLM x ψ L hL hψ η : E → E [⋀^Fin k]→L[ℝ] ℝ) =ᶠ[𝓝 z]
      form.inChartAt x := by
    filter_upwards [hψz, extChartAt_target_mem_nhds' hz] with w hw hwt
    rw [chartPullbackCLM_apply_of_mem _ _ _ _ _ _ hwt, hw, one_smul]
  have hd := form.differentiableWithinAt_range_inChartAt_of_mdifferentiableAt
    (x := (extChartAt I x).symm z) ((formEquiv η).contMDiff.mdifferentiableAt (by simp))
  rw [hev.extDeriv_eq, chartPullbackCLM_apply_of_mem _ _ _ _ _ _ hz, hψz.self_of_nhds, one_smul,
    coe_formEquiv_extDerivCLM, form.inChartAt_mextDeriv hz hd, I.range_eq_univ,
    extDerivWithin_univ]

end TauCeti.TestForm
