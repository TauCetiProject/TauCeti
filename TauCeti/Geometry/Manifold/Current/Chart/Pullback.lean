/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.Atlas
public import TauCeti.Geometry.Manifold.Current.Boundary
public import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.Chart
import TauCeti.Geometry.Manifold.VectorBundle.Section.ChartLocalization
import TauCeti.Geometry.Manifold.DifferentialForm.Continuity
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Topology.VectorBundle.ContinuousAlternatingMap

/-!
# Localized coordinate pullbacks of manifold test forms

A smooth cutoff whose support fits inside the coordinate chart yields a continuous linear
map from manifold test forms into Euclidean test forms supported in a fixed compact set.
At points where the cutoffs agree, the localized forms on overlapping preferred charts
transform covariantly under the derivative of the coordinate change. Near points where the
cutoff is identically one, the localized pullback commutes with the exterior derivative.
Conversely, Euclidean tests on the chart target extend by zero after derivative pullback,
defining the coordinate current of a manifold current.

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

omit [FiniteDimensional ℝ E] in
private theorem formChart_symm_apply (x : M) {z : E} (hz : z ∈ (extChartAt I x).target) :
    (chartFor x).symm z = (extChartAt I x).symm z := by
  rw [← formChart_target (k := k)] at hz
  have hs := (chartFor x).map_target hz
  rw [formChart_source] at hs
  exact ((extChartAt I x).left_inv hs).symm.trans
    (congrArg (extChartAt I x).symm (TauCeti.extChartAt_baseSetChart_symm V x hz))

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
  unfold chartPullbackCLM
  rw [ContinuousLinearMap.comp_apply, Bundle.Trivialization.chartLocalizationCLM_apply,
    Bundle.Trivialization.chartLocalization_apply_of_mem _ _ _ _ _ _ _ _ _ hz',
    formChart_symm_apply x hz, RoughForm.inChartAt_eq_trivializationAt _ _ hz]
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
  rw [hev.extDeriv_eq, chartPullbackCLM_apply_of_mem _ _ _ _ _ _ hz, hψz.self_of_nhds, one_smul,
    coe_formEquiv_extDerivCLM]
  have hη : IsSmoothForm I 1 form := η.isSmoothForm_formEquiv.of_le (by simp)
  exact hη.inChartAt_mextDeriv_eq_extDeriv x
    ((isOpen_extChartAt_target (I := I) x).interior_eq.symm ▸ hz)

end TauCeti.TestForm

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

local notation "A" => (E [⋀^Fin k]→L[ℝ] ℝ)
local notation "V" => (fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ)
local notation "frame" => trivializationAt A V
local notation "chartFor" => TauCeti.baseSetChart A I V

namespace TestForm

variable [T2Space M] (x : M)

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem formChart_targetOpens :
    extChartTargetOpens I x = ⟨(chartFor x).target, (chartFor x).open_target⟩ :=
  Opens.ext ((coe_extChartTargetOpens x).trans (formChart_target x).symm)

private def chartExtendFormCLM :
    𝓓(extChartTargetOpens I x, A) →L[ℝ] BundleTest I A V :=
  ((frame x).chartTestCLM (chartFor x) (contMDiffOn_baseSetChart V x)
    (baseSetChart_source_subset V x)).comp
      (TestFunction.congrCLE ℝ (formChart_targetOpens (k := k) x)).toContinuousLinearMap

private theorem chartExtendFormCLM_apply (φ : 𝓓(extChartTargetOpens I x, A)) :
    chartExtendFormCLM x φ =
      (frame x).chartTestCLM (chartFor x) (contMDiffOn_baseSetChart V x)
        (baseSetChart_source_subset V x)
        (TestFunction.congrCLE ℝ (formChart_targetOpens (k := k) x) φ) := by
  rw [chartExtendFormCLM, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]

private theorem chartExtendFormCLM_apply_of_mem (φ : 𝓓(extChartTargetOpens I x, A))
    {y : M} (hy : y ∈ (extChartAt I x).source) :
    chartExtendFormCLM x φ y = (frame x).symmL ℝ y (φ (extChartAt I x y)) := by
  rw [← formChart_source (k := k)] at hy
  rw [chartExtendFormCLM_apply, Trivialization.chartTestCLM_apply_of_mem _ _ _ _ _ hy,
    TestFunction.coe_congrCLE, coe_baseSetChart]

/-- Pull back a Euclidean test form on the chart target and extend by zero. -/
def chartExtendCLM : 𝓓(extChartTargetOpens I x, A) →L[ℝ] TestForm I M k :=
  formEquiv.symm.toContinuousLinearMap.comp (chartExtendFormCLM x)

private theorem formEquiv_chartExtendCLM (φ : 𝓓(extChartTargetOpens I x, A)) :
    formEquiv (chartExtendCLM x φ) = chartExtendFormCLM x φ :=
  ContinuousLinearEquiv.apply_symm_apply _ _

/-- On the chart source, the extended form is the usual derivative pullback. -/
theorem formEquiv_chartExtendCLM_apply_of_mem (φ : 𝓓(extChartTargetOpens I x, A))
    {y : M} (hy : y ∈ (extChartAt I x).source) :
    formEquiv (chartExtendCLM x φ) y =
      (φ (extChartAt I x y)).compContinuousLinearMap
        (mfderiv I 𝓘(ℝ, E) (extChartAt I x) y) := by
  have hyf : y ∈ (frame x).baseSet :=
    baseSetChart_source_subset V x ((formChart_source x).ge hy)
  rw [formEquiv_chartExtendCLM, chartExtendFormCLM_apply_of_mem x φ hy,
    Trivialization.symmL_apply (R := ℝ) _ hyf]
  have hb : y ∈ (trivializationAt E (TangentSpace I : M → Type _) x).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I]
  rw [FiberBundle.trivializationAt_continuousAlternatingMap_symm_apply x hb,
    TangentBundle.continuousLinearMapAt_trivializationAt
      (by simpa only [extChartAt_source] using hy)]

/-- The extension is zero off the chart source. -/
theorem formEquiv_chartExtendCLM_apply_of_notMem (φ : 𝓓(extChartTargetOpens I x, A))
    {y : M} (hy : y ∉ (extChartAt I x).source) : formEquiv (chartExtendCLM x φ) y = 0 := by
  rw [← formChart_source (k := k)] at hy
  rw [formEquiv_chartExtendCLM, chartExtendFormCLM_apply,
    Trivialization.chartTestCLM_apply_of_notMem _ _ _ _ _ hy]

/-- The extension of a test supported in `Ω` vanishes off the subset of the manifold corresponding
to `Ω`. -/
theorem formEquiv_chartExtendCLM_monoCLM_apply_of_notMem
    {Ω : Opens E} (hΩ : Ω ≤ extChartTargetOpens I x) (φ : 𝓓(Ω, A)) {p : M}
    (hp : p ∉ (extChartAt I x).symm '' Ω) :
    formEquiv (I := I) (M := M) (chartExtendCLM x (TestFunction.monoCLM ℝ φ)) p = 0 := by
  by_cases hpx : p ∈ (extChartAt I x).source
  · have h0 : φ (extChartAt I x p) = 0 := image_eq_zero_of_notMem_tsupport fun hx ↦
      hp ⟨_, φ.tsupport_subset hx, (extChartAt I x).left_inv hpx⟩
    rw [formEquiv_chartExtendCLM_apply_of_mem x _ hpx, TestFunction.coe_monoCLM_of_le le_rfl hΩ, h0]
    -- The pullback of `0` is `0`. The tangent space of `E` is `E` only by unfolding, which prevents
    -- rewriting with `ContinuousAlternatingMap.compContinuousLinearMapCLM_apply`.
    exact (ContinuousAlternatingMap.compContinuousLinearMapCLM_apply _ _).symm.trans (map_zero _)
  · exact formEquiv_chartExtendCLM_apply_of_notMem x _ hpx

/-- Closed support of a chart test extends exactly through the inverse chart. -/
theorem tsupport_chartExtendCLM (φ : 𝓓(extChartTargetOpens I x, A)) :
    closure {y | chartExtendCLM x φ y ≠ 0} = (extChartAt I x).symm '' tsupport φ := by
  rw [← closure_support_formEquiv, formEquiv_chartExtendCLM, chartExtendFormCLM_apply,
    Trivialization.coe_chartTestCLM, ← ContMDiffSection.tsupport_def,
    Trivialization.tsupport_chartTestSection, TestFunction.coe_congrCLE]
  exact image_congr fun _ hz ↦ formChart_symm_apply x
    (mem_extChartTargetOpens.1 (φ.tsupport_subset hz))

/-- Every manifold test supported in the chart source is the extension of a Euclidean test. -/
theorem exists_chartExtendCLM_eq {s : TestForm I M k}
    (hs : closure {y | s y ≠ 0} ⊆ (extChartAt I x).source) :
    ∃ φ : 𝓓(extChartTargetOpens I x, A), chartExtendCLM x φ = s := by
  rw [← closure_support_formEquiv, ← formChart_source (k := k)] at hs
  obtain ⟨φ, hφ⟩ := (frame x).exists_chartTestCLM_eq_of_tsupport_subset
    (contMDiffOn_baseSetChart V x) (contMDiffOn_baseSetChart_symm V x)
    (baseSetChart_source_subset V x) hs
  refine ⟨(TestFunction.congrCLE ℝ (formChart_targetOpens (k := k) x)).symm φ,
    formEquiv.injective ?_⟩
  rw [formEquiv_chartExtendCLM, chartExtendFormCLM_apply, ContinuousLinearEquiv.apply_symm_apply,
    hφ]

/-- In the coordinates of the chart, the extension of a Euclidean test form is that test form. -/
theorem inChartAt_formEquiv_chartExtendCLM_apply_of_mem (φ : 𝓓(extChartTargetOpens I x, A))
    {z : E} (hz : z ∈ (extChartAt I x).target) :
    RoughForm.inChartAt (I := I) (M := M) (fun y ↦ formEquiv (chartExtendCLM x φ) y) x z = φ z := by
  rw [RoughForm.inChartAt_eq_trivializationAt _ _ hz]
  have hy := (extChartAt I x).map_target hz
  have hyf : (extChartAt I x).symm z ∈ (frame x).baseSet :=
    baseSetChart_source_subset V x ((formChart_source x).ge hy)
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hyf,
    formEquiv_chartExtendCLM, chartExtendFormCLM_apply_of_mem x φ hy,
    Trivialization.continuousLinearMapAt_symmL _ hyf, (extChartAt I x).right_inv hz]

/-- Reading an extended Euclidean test back in the same chart multiplies it by the cutoff. -/
theorem chartPullbackCLM_chartExtendCLM_apply_of_mem
    (ψ : C^∞⟮I, M; ℝ⟯) (L : Compacts E)
    (hL : (L : Set E) ⊆ (extChartAt I x).target)
    (hψ : MapsTo (extChartAt I x) (tsupport ψ) L)
    (φ : 𝓓(extChartTargetOpens I x, A)) {z : E} (hz : z ∈ (extChartAt I x).target) :
    chartPullbackCLM x ψ L hL hψ (chartExtendCLM x φ) z =
      ψ ((extChartAt I x).symm z) • φ z := by
  rw [chartPullbackCLM_apply_of_mem _ _ _ _ _ _ hz,
    inChartAt_formEquiv_chartExtendCLM_apply_of_mem x φ hz]

end TestForm

namespace Current

variable [T2Space M] (x : M)

/-- The distributional current in the coordinates of the preferred extended chart. -/
def toChart (T : Current I M k) : 𝓓(extChartTargetOpens I x, A) →L[ℝ] ℝ :=
  (T : TestForm I M k →L[ℝ] ℝ).comp (TestForm.chartExtendCLM x)

/-- The coordinate current acts on a test by evaluating its pullback extended by zero. -/
@[simp] theorem toChart_apply (T : Current I M k) (φ : 𝓓(extChartTargetOpens I x, A)) :
    toChart x T φ = T (TestForm.chartExtendCLM x φ) := by
  rw [toChart]
  rfl

/-- The expression of the zero current in a chart is zero. -/
@[simp]
theorem toChart_zero : toChart x (0 : Current I M k) = 0 := by
  ext φ
  simp

/-- The expression of a sum of currents in a chart is the sum of their expressions. -/
@[simp]
theorem toChart_add (T S : Current I M k) : toChart x (T + S) = toChart x T + toChart x S := by
  ext φ
  simp

/-- The expression of the opposite of a current in a chart is the opposite of its expression. -/
@[simp]
theorem toChart_neg (T : Current I M k) : toChart x (-T) = -toChart x T := by
  ext φ
  simp

/-- The expression of a difference of currents in a chart is the difference of their
expressions. -/
@[simp]
theorem toChart_sub (T S : Current I M k) : toChart x (T - S) = toChart x T - toChart x S := by
  ext φ
  simp

/-- The expression of a real multiple of a current in a chart is the multiple of its expression. -/
@[simp]
theorem toChart_smul (c : ℝ) (T : Current I M k) : toChart x (c • T) = c • toChart x T := by
  ext φ
  simp

/-- The expression of an integer multiple of a current in a chart is the multiple of its
expression. -/
@[simp]
theorem toChart_zsmul (n : ℤ) (T : Current I M k) : toChart x (n • T) = n • toChart x T := by
  ext φ
  simp

/-- The expression of a finite sum of currents in a chart is the sum of their expressions. -/
@[simp]
theorem toChart_sum {ι : Type*} (s : Finset ι) (T : ι → Current I M k) :
    toChart x (∑ i ∈ s, T i) = ∑ i ∈ s, toChart x (T i) := by
  ext φ
  simp

end Current

end TauCeti
