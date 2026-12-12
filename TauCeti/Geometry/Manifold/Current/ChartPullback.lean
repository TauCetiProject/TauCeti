/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Current.TestForm
public import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.DifferentialForm.Chart
import TauCeti.Geometry.Manifold.VectorBundle.Section.ChartLocalization
import TauCeti.Geometry.Manifold.DifferentialForm.Continuity

/-!
# Localized coordinate pullbacks of manifold test forms

A smooth cutoff whose support fits inside the coordinate chart yields a continuous linear
map from manifold test forms into Euclidean test forms supported in a fixed compact set.
At points where the cutoffs agree, the localized forms on overlapping preferred charts
transform covariantly under the derivative of the coordinate change. Conversely, Euclidean
tests on the chart target extend by zero after derivative pullback, defining the coordinate
current of a manifold current.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, §6.3, for localization
  of test functions and distributions on smooth manifolds.
* G. de Rham, *Variétés différentielles*, Chapter III, for manifold currents on compactly supported
  test forms.
-/

public section

noncomputable section

open Bundle Set TopologicalSpace
open scoped Manifold ContDiff Distributions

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

end TauCeti.TestForm

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

local notation "A" => (E [⋀^Fin k]→L[ℝ] ℝ)
local notation "V" => (fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ)
local notation "frame" => trivializationAt A V

local notation "currentChart" =>
  (fun x : M ↦ OpenPartialHomeomorph.extendTrans (chartAt H x) I (Homeomorph.refl E))

/-- The open target of the preferred extended chart at a point of a boundaryless manifold. -/
def currentChartTarget (I : ModelWithCorners ℝ E H) [I.Boundaryless] (x : M) : Opens E :=
  ⟨((chartAt H x).extendTrans I (Homeomorph.refl E)).target,
    ((chartAt H x).extendTrans I (Homeomorph.refl E)).open_target⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The open chart target has the same underlying set as the preferred extended chart. -/
@[simp] theorem coe_currentChartTarget (x : M) :
    (currentChartTarget I x : Set E) = (extChartAt I x).target := by
  exact congrArg PartialEquiv.target ((chartAt H x).toPartialEquiv_extendTrans_refl I)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The inverse preferred chart embeds its open target as an open subset of the manifold. -/
theorem isOpenEmbedding_currentChartSymm (x : M) :
    Topology.IsOpenEmbedding (fun z : currentChartTarget I x ↦ (extChartAt I x).symm z) := by
  -- Identify the target subtypes explicitly, without relying on the reduction of
  -- bundled-open membership across module boundaries.
  let c := (chartAt H x).extendTrans I (Homeomorph.refl E)
  let e : currentChartTarget I x ≃ₜ c.symm.source :=
    (Homeomorph.refl E).subtype fun z ↦ by
      simp only [Homeomorph.refl_apply, id_eq, OpenPartialHomeomorph.symm_source,
        ← SetLike.mem_coe, currentChartTarget, Opens.coe_mk, c]
  have he := c.symm.isOpenEmbedding_restrict.comp e.isOpenEmbedding
  convert he using 1
  ext z
  simp only [Function.comp_apply, Set.domRestrict_apply, e, Homeomorph.subtype_apply_coe,
    Homeomorph.refl_apply, id_eq, c, OpenPartialHomeomorph.coe_extendTrans_refl_symm, extChartAt]

namespace TestForm

variable [T2Space M] (x : M)

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem currentChart_source_subset_frame (x : M) :
    (currentChart x).source ⊆ (frame x).baseSet := by
  rw [OpenPartialHomeomorph.extendTrans_source,
    FiberBundle.trivializationAt_continuousAlternatingMap_baseSet,
    TangentBundle.trivializationAt_baseSet]
  simp

private def chartExtendFormCLM :
    𝓓(currentChartTarget I x, A) →L[ℝ] BundleTest I A V :=
  (frame x).chartTestCLM (currentChart x)
    ((chartAt H x).contMDiffOn_extendTrans (IsManifold.chart_mem_maximalAtlas x)
      contDiff_id.contDiffOn)
    (currentChart_source_subset_frame x)

/-- Pull back a Euclidean test form on the chart target and extend by zero. -/
def chartExtendCLM : 𝓓(currentChartTarget I x, A) →L[ℝ] TestForm I M k :=
  formEquiv.symm.toContinuousLinearMap.comp (chartExtendFormCLM x)

private theorem formEquiv_chartExtendCLM (φ : 𝓓(currentChartTarget I x, A)) :
    formEquiv (chartExtendCLM x φ) = chartExtendFormCLM x φ :=
  ContinuousLinearEquiv.apply_symm_apply _ _

/-- On the chart source, the extended form is the usual derivative pullback. -/
theorem formEquiv_chartExtendCLM_apply_of_mem (φ : 𝓓(currentChartTarget I x, A))
    {y : M} (hy : y ∈ (extChartAt I x).source) :
    formEquiv (chartExtendCLM x φ) y =
      (φ (extChartAt I x y)).compContinuousLinearMap
        (mfderiv I 𝓘(ℝ, E) (extChartAt I x) y) := by
  have hy' : y ∈ (currentChart x).source := by
    simpa only [OpenPartialHomeomorph.extendTrans_source, extChartAt_source] using hy
  have hyf := currentChart_source_subset_frame (k := k) x hy'
  rw [formEquiv_chartExtendCLM]
  refine ((frame x).chartTestCLM_apply_of_mem (currentChart x)
    ((chartAt H x).contMDiffOn_extendTrans (IsManifold.chart_mem_maximalAtlas x)
      contDiff_id.contDiffOn)
    (currentChart_source_subset_frame x) φ hy').trans ?_
  rw [Trivialization.symmL_apply (R := ℝ) _ hyf]
  rw [OpenPartialHomeomorph.coe_extendTrans_refl]
  rw [FiberBundle.trivializationAt_continuousAlternatingMap]
  have hb : y ∈ (trivializationAt E (TangentSpace I : M → Type _) x).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I]
  -- The bundle trivialization is the promoted alternating-map pretrivialization;
  -- its inverse is definitionally the same map, with no separate projection lemma.
  change (Pretrivialization.continuousAlternatingMap ℝ (Fin k)
    (trivializationAt E (TangentSpace I : M → Type _) x)
    (trivializationAt ℝ (fun _ : M ↦ ℝ) x)).symm y (φ (extChartAt I x y)) = _
  rw [Pretrivialization.continuousAlternatingMap_symm_apply' ⟨hb, by simp⟩,
    TangentBundle.continuousLinearMapAt_trivializationAt
      (by simpa only [extChartAt_source] using hy)]
  simp [Trivial.fiberBundle_trivializationAt']

/-- The extension is zero off the chart source. -/
theorem formEquiv_chartExtendCLM_apply_of_notMem (φ : 𝓓(currentChartTarget I x, A))
    {y : M} (hy : y ∉ (extChartAt I x).source) : formEquiv (chartExtendCLM x φ) y = 0 := by
  rw [formEquiv_chartExtendCLM]
  exact (frame x).chartTestCLM_apply_of_notMem (currentChart x)
    ((chartAt H x).contMDiffOn_extendTrans (IsManifold.chart_mem_maximalAtlas x)
      contDiff_id.contDiffOn)
    (currentChart_source_subset_frame x) φ (by
      simpa only [OpenPartialHomeomorph.extendTrans_source, extChartAt_source] using hy)

/-- Closed support of a chart test extends exactly through the inverse chart. -/
theorem tsupport_chartExtendCLM (φ : 𝓓(currentChartTarget I x, A)) :
    closure {y | chartExtendCLM x φ y ≠ 0} = (extChartAt I x).symm '' tsupport φ := by
  calc
    _ = closure {y | formEquiv (chartExtendCLM x φ) y ≠ 0} := by
      exact congrArg closure (Set.ext fun _ ↦ not_congr formEquiv_apply_eq_zero_iff.symm)
    _ = (extChartAt I x).symm '' tsupport φ := by
      rw [formEquiv_chartExtendCLM, ← ContMDiffSection.tsupport_def]
      have hv := (frame x).val_symm_chartTestCLM (currentChart x)
        ((chartAt H x).contMDiffOn_extendTrans (IsManifold.chart_mem_maximalAtlas x)
          contDiff_id.contDiffOn)
        (currentChart_source_subset_frame x) φ
      -- Keep the local extension map bundled while passing to section support;
      -- unfolding its application would expose the test-domain coercion to rewriting.
      change ((BundleTest.ofCompactlySupported I A V).symm (chartExtendFormCLM x φ)).val = _ at hv
      have ht := (frame x).tsupport_chartTestSection (n := ⊤) (currentChart x)
        ((chartAt H x).contMDiffOn_extendTrans (IsManifold.chart_mem_maximalAtlas x)
          contDiff_id.contDiffOn) (currentChart_source_subset_frame x) φ
      rw [OpenPartialHomeomorph.coe_extendTrans_refl_symm] at ht
      exact (congrArg ContMDiffSection.tsupport hv).trans ht

/-- Every manifold test supported in the chart source is the extension of a Euclidean test. -/
theorem exists_chartExtendCLM_eq {s : TestForm I M k}
    (hs : closure {y | s y ≠ 0} ⊆ (extChartAt I x).source) :
    ∃ φ : 𝓓(currentChartTarget I x, A), chartExtendCLM x φ = s := by
  have hsf : closure {y | formEquiv s y ≠ 0} ⊆ (currentChart x).source := by
    have hsupp : {y | formEquiv s y ≠ 0} = {y | s y ≠ 0} :=
      Set.ext fun _ ↦ not_congr formEquiv_apply_eq_zero_iff
    simpa only [hsupp, OpenPartialHomeomorph.extendTrans_source, extChartAt_source] using hs
  obtain ⟨φ, hφ⟩ := (frame x).exists_chartTestCLM_eq_of_tsupport_subset
    (c := currentChart x)
    ((chartAt H x).contMDiffOn_extendTrans (IsManifold.chart_mem_maximalAtlas x)
      contDiff_id.contDiffOn)
    ((chartAt H x).contMDiffOn_extendTrans_symm (IsManifold.chart_mem_maximalAtlas x)
      contDiff_id.contDiffOn) (currentChart_source_subset_frame x) hsf
  exact ⟨φ, formEquiv.injective ((formEquiv_chartExtendCLM x φ).trans hφ)⟩

/-- Reading an extended Euclidean test back in the same chart multiplies it by the cutoff. -/
theorem chartPullbackCLM_chartExtendCLM_apply_of_mem
    (ψ : C^∞⟮I, M; ℝ⟯) (L : Compacts E)
    (hL : (L : Set E) ⊆ (extChartAt I x).target)
    (hψ : MapsTo (extChartAt I x) (tsupport ψ) L)
    (φ : 𝓓(currentChartTarget I x, A)) {z : E} (hz : z ∈ (extChartAt I x).target) :
    chartPullbackCLM x ψ L hL hψ (chartExtendCLM x φ) z =
      ψ ((extChartAt I x).symm z) • φ z := by
  rw [chartPullbackCLM_apply_of_mem _ _ _ _ _ _ hz,
    RoughForm.inChartAt_eq_trivializationAt _ _ hz]
  simp only [formEquiv_chartExtendCLM]
  have hy : (extChartAt I x).symm z ∈ (currentChart x).source := by
    simpa only [OpenPartialHomeomorph.extendTrans_source, extChartAt_source] using
      (extChartAt I x).map_target hz
  have hyf := currentChart_source_subset_frame (k := k) x hy
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hyf]
  have h := (frame x).chartTestCLM_apply_of_mem (currentChart x)
    ((chartAt H x).contMDiffOn_extendTrans (IsManifold.chart_mem_maximalAtlas x)
      contDiff_id.contDiffOn)
    (currentChart_source_subset_frame x) φ hy
  rw [OpenPartialHomeomorph.coe_extendTrans_refl] at h
  -- Name the specialization without unfolding the bundled map in the goal:
  -- this preserves its test-domain type while rewriting the pointwise equation.
  change chartExtendFormCLM x φ ((extChartAt I x).symm z) =
    (frame x).symmL ℝ _ (φ (extChartAt I x ((extChartAt I x).symm z))) at h
  rw [h, Trivialization.continuousLinearMapAt_symmL _ hyf, (extChartAt I x).right_inv hz]

end TestForm

namespace Current

variable [T2Space M] (x : M)

/-- The distributional current in the coordinates of the preferred extended chart. -/
def toChart (T : Current I M k) : 𝓓(currentChartTarget I x, A) →L[ℝ] ℝ :=
  (T : TestForm I M k →L[ℝ] ℝ).comp (TestForm.chartExtendCLM x)

/-- The coordinate current acts on a test by evaluating its pullback extended by zero. -/
@[simp] theorem toChart_apply (T : Current I M k) (φ : 𝓓(currentChartTarget I x, A)) :
    toChart x T φ = T (TestForm.chartExtendCLM x φ) := by
  rw [toChart]
  rfl

end Current

end TauCeti
