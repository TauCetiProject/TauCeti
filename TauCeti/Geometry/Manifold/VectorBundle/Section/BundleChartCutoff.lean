/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.Cutoff
public import TauCeti.Analysis.Distribution.TestFunction.Schwartz
public import TauCeti.Geometry.Manifold.VectorBundle.Section.ChartComponent
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SmulLeft
import TauCeti.Analysis.Distribution.ComplexPairing

/-!
# Bundle chart cutoffs

Let `V → M` be a smooth real vector bundle with model fibre `F`. A **bundle chart cutoff**
(`TauCeti.BundleChartCutoff`) consists of a chart `c` of `M` with smooth inverse, a frame `t` of `V`
over its source and a complex test function `ψ` on the chart target. It reads objects on `M` in the
chart and the frame, in two dual ways.

* A real functional `T` on the bundle tests `TauCeti.BundleTest I F V`, for instance a
  distributional section of a bundle, is read as the tempered distributions `ψ T_v`
  (`TauCeti.BundleChartCutoff.localization`), where `T_v` is the component `φ ↦ T (φ • v)` of `T`
  along `v : F` in the chart and the frame (`Bundle.Trivialization.chartComponent`).
* A bundle test `s` is read, for a smooth function `ρ` on `M` with compact support in the chart
  source, as the test function `y ↦ ρ (c⁻¹ y) t (s (c⁻¹ y))` on the chart target
  (`TauCeti.BundleChartCutoff.localize`), and, for a functional `β` on `F`, as the complex Schwartz
  function `y ↦ ρ (c⁻¹ y) β (t (s (c⁻¹ y)))` (`TauCeti.BundleChartCutoff.testCoord`).

The two readings are related by `TauCeti.BundleChartCutoff.localization_apply_of_forall`: `ψ T_v`
paired with a Schwartz function `f` is `T` on the extension of `ψ f` through the chart, along `v`.
Extending `localize ρ s` back through the chart gives `ρ s`
(`TauCeti.BundleChartCutoff.chartTestCLM_localize`).

## Main declarations

* `TauCeti.BundleChartCutoff`: a chart, a frame over its source and a test function on its target.
* `TauCeti.BundleChartCutoff.nonvanishingSet` and `TauCeti.BundleChartCutoff.tsupport`: where the
  cutoff does not vanish, and its closed support, read on `M`.
* `TauCeti.BundleChartCutoff.localization`: the cut-off component `ψ T_v` of a functional `T`.
* `TauCeti.BundleChartCutoff.localize` and `TauCeti.BundleChartCutoff.testCoord`: bundle tests
  cut off by `ρ` and read in the chart and the frame.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  Appendix B.1 (local Sobolev spaces on manifolds, defined chart by chart).
* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 4, §3
  (Sobolev spaces on manifolds through cutoffs and charts).
-/

public section

noncomputable section

open Bundle Set TopologicalSpace Complex ContMDiffSection Distribution
open scoped Manifold ContDiff Distributions SchwartzMap CompactConvergenceCLM

namespace TauCeti

attribute [local instance] ContMDiffSection.ChartTestData.memTrivializationAtlas

section Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]
  (F : Type*) [NormedAddCommGroup F]
  (V : M → Type*) [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V]

/-- A **bundle chart cutoff** for a vector bundle `V → M`: a smooth chart `c` of `M` with smooth
inverse, a frame of `V` over its source, and a complex test function `ψ` on the target of `c`. It
reads a functional on bundle tests of `V` as tempered distributions on the model space
(`TauCeti.BundleChartCutoff.localization`). -/
structure BundleChartCutoff extends ChartTestData I F V ⊤ where
  /-- The chart has a smooth inverse on its target. -/
  contMDiffOn_chart_symm : ContMDiffOn 𝓘(ℝ, E) I ∞ chart.symm chart.target
  /-- The cutoff, a test function on the chart target. -/
  cutoff : 𝓓(⟨chart.target, chart.open_target⟩, ℂ)

end Structure

namespace BundleChartCutoff

section Sets

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F]
  {V : M → Type*} [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] (C : BundleChartCutoff I F V)

/-- The points of the manifold where the cutoff `ψ` does not vanish: the points `x` of the chart
source with `ψ (c x) ≠ 0`. -/
def nonvanishingSet : Set M := C.chart.source ∩ C.chart ⁻¹' {y | C.cutoff y ≠ 0}

@[simp]
theorem mem_nonvanishingSet {x : M} :
    x ∈ C.nonvanishingSet ↔ x ∈ C.chart.source ∧ C.cutoff (C.chart x) ≠ 0 :=
  Iff.rfl

theorem isOpen_nonvanishingSet : IsOpen C.nonvanishingSet :=
  C.chart.isOpen_inter_preimage (isOpen_ne_fun C.cutoff.continuous continuous_const)

/-- The closed support of the cutoff read on the manifold: the image of `tsupport ψ` under the
inverse of the chart. -/
def tsupport : Set M := C.chart.symm '' _root_.tsupport C.cutoff

theorem tsupport_def : C.tsupport = C.chart.symm '' _root_.tsupport C.cutoff :=
  (rfl)

@[simp]
theorem mem_tsupport {x : M} :
    x ∈ C.tsupport ↔ ∃ y ∈ _root_.tsupport C.cutoff, C.chart.symm y = x :=
  Iff.rfl

theorem isCompact_tsupport : IsCompact C.tsupport :=
  C.cutoff.hasCompactSupport.isCompact.image_of_continuousOn
    (C.chart.continuousOn_symm.mono C.cutoff.tsupport_subset)

end Sets

/-! ### Reading bundle tests in the chart -/

section Localize

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  (C : BundleChartCutoff I F V)
  (ρ : C^∞⟮I, M; ℝ⟯) (hρc : HasCompactSupport ρ) (hρ : _root_.tsupport ρ ⊆ C.chart.source)

/-- The **localization of bundle tests** by `ρ`: the bundle test `s` goes to the test function
`y ↦ ρ (c⁻¹ y) t (s (c⁻¹ y))` on the chart target, read in the chart `c` and the frame `t`
(`Bundle.Trivialization.chartLocalizationCLM`). -/
def localize : BundleTest I F V →L[ℝ] 𝓓(⟨C.chart.target, C.chart.open_target⟩, F) :=
  TestFunction.ofSupportedInCLM ℝ (image_subset_iff.2 fun _ hz ↦ C.chart.map_source (hρ hz)) ∘L
    C.trivialization.chartLocalizationCLM C.chart C.contMDiffOn_chart_symm C.source_subset ρ
      ⟨C.chart '' _root_.tsupport ρ, hρc.isCompact.image_of_continuousOn
        (C.chart.continuousOn.mono hρ)⟩
      (image_subset_iff.2 fun _ hz ↦ C.chart.map_source (hρ hz)) (mapsTo_image _ _)

theorem localize_apply_of_mem (s : BundleTest I F V) {y : E} (hy : y ∈ C.chart.target) :
    C.localize ρ hρc hρ s y = ρ (C.chart.symm y) •
      (C.trivialization ⟨C.chart.symm y, s (C.chart.symm y)⟩).2 := by
  simp [localize, Bundle.Trivialization.chartLocalizationCLM_apply,
    C.trivialization.chartLocalization_apply_of_mem _ _ _ _ _ _ _ _ hy]

theorem localize_apply_of_notMem (s : BundleTest I F V) {y : E} (hy : y ∉ C.chart.target) :
    C.localize ρ hρc hρ s y = 0 := by
  simp [localize, Bundle.Trivialization.chartLocalizationCLM_apply,
    C.trivialization.chartLocalization_apply_of_notMem _ _ _ _ _ _ _ _ hy]

/-- A bundle test vanishing wherever `ρ` does not has zero localization by `ρ`. -/
theorem localize_eq_zero {s : BundleTest I F V} (hs : ∀ x, ρ x ≠ 0 → s x = 0) :
    C.localize ρ hρc hρ s = 0 := by
  ext y
  by_cases hy : y ∈ C.chart.target
  · rw [localize_apply_of_mem _ _ _ _ _ hy]
    by_cases hz : ρ (C.chart.symm y) = 0
    · simp [hz]
    have hb := C.source_subset (C.chart.map_target hy)
    have h0 := C.trivialization.apply_mk_symm hb 0
    rw [← Bundle.Trivialization.symmL_apply (R := ℝ) _ hb, map_zero] at h0
    simp [hs _ hz, h0]
  · simp [localize_apply_of_notMem _ _ _ _ _ hy]

/-- The **coordinate of bundle tests** along `β : F →L[ℝ] ℝ`, cut off by `ρ`: the bundle test `s`
goes to the complex Schwartz function `y ↦ ρ (c⁻¹ y) β (t (s (c⁻¹ y)))` on the model space,
extended by zero off the chart target. -/
def testCoord (β : F →L[ℝ] ℝ) : BundleTest I F V →L[ℝ] 𝓢(E, ℂ) :=
  TestFunction.toSchwartzMapCLM ℝ ∘L TestFunction.postcompCLM (ofRealCLM ∘L β) ∘L
    C.localize ρ hρc hρ

theorem testCoord_apply (β : F →L[ℝ] ℝ) (s : BundleTest I F V) (y : E) :
    C.testCoord ρ hρc hρ β s y = (β (C.localize ρ hρc hρ s y) : ℂ) := by
  simp [testCoord, TestFunction.toSchwartzMapCLM_apply]

theorem testCoord_apply_of_mem (β : F →L[ℝ] ℝ) (s : BundleTest I F V) {y : E}
    (hy : y ∈ C.chart.target) :
    C.testCoord ρ hρc hρ β s y = (ρ (C.chart.symm y) *
      β (C.trivialization ⟨C.chart.symm y, s (C.chart.symm y)⟩).2 : ℝ) := by
  rw [testCoord_apply, localize_apply_of_mem _ _ _ _ _ hy, map_smul, smul_eq_mul]

theorem testCoord_apply_of_notMem (β : F →L[ℝ] ℝ) (s : BundleTest I F V) {y : E}
    (hy : y ∉ C.chart.target) : C.testCoord ρ hρc hρ β s y = 0 := by
  rw [testCoord_apply, localize_apply_of_notMem _ _ _ _ _ hy, map_zero, ofReal_zero]

/-- A bundle test vanishing wherever `ρ` does not has zero coordinates cut off by `ρ`. -/
theorem testCoord_eq_zero (β : F →L[ℝ] ℝ) {s : BundleTest I F V} (hs : ∀ x, ρ x ≠ 0 → s x = 0) :
    C.testCoord ρ hρc hρ β s = 0 := by
  rw [testCoord, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    C.localize_eq_zero ρ hρc hρ hs, map_zero, map_zero]

variable [T2Space M]

/-- Extending the localization of `s` by `ρ` back through the chart and the frame gives `ρ s`. -/
theorem chartTestCLM_localize (s : BundleTest I F V) :
    C.trivialization.chartTestCLM C.chart C.contMDiffOn_chart C.source_subset
      (C.localize ρ hρc hρ s) = BundleTest.smulLeftCLM ρ s := by
  refine BundleTest.ext fun x ↦ ?_
  rw [Bundle.Trivialization.coe_chartTestCLM, BundleTest.smulLeftCLM_apply, localize,
    ContinuousLinearMap.comp_apply, TestFunction.coe_ofSupportedInCLM,
    Bundle.Trivialization.chartLocalizationCLM_apply,
    Bundle.Trivialization.chartTestSection_chartLocalization _ _ _ _ _ _ _ _ C.contMDiffOn_chart hρ,
    ContMDiffSection.smul_apply]

/-- The coordinate along `β`, cut off by `ρ`, of the extension of `φ • v` through the chart and the
frame is `y ↦ β v ρ (c⁻¹ y) φ y`. -/
theorem testCoord_chartTestCLM_apply (β : F →L[ℝ] ℝ)
    (φ : 𝓓(⟨C.chart.target, C.chart.open_target⟩, ℝ)) (v : F) (y : E) :
    C.testCoord ρ hρc hρ β (C.trivialization.chartTestCLM C.chart C.contMDiffOn_chart
        C.source_subset (TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ v) φ)) y =
      (β v * ρ (C.chart.symm y) * φ y : ℝ) := by
  by_cases hy : y ∈ C.chart.target
  · have hs := C.source_subset (C.chart.map_target hy)
    rw [testCoord_apply_of_mem _ _ _ _ _ _ hy]
    simp [Bundle.Trivialization.chartTestCLM_apply_of_mem _ _ _ _ _ (C.chart.map_target hy),
      C.chart.right_inv hy, Bundle.Trivialization.symmL_apply _ hs,
      Bundle.Trivialization.apply_mk_symm _ hs]
    ring
  · rw [testCoord_apply_of_notMem _ _ _ _ _ _ hy,
      image_eq_zero_of_notMem_tsupport fun hy' ↦ hy (φ.tsupport_subset hy'), mul_zero, ofReal_zero]

end Localize

/-! ### Localization of functionals -/

section Localization

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

variable (C : BundleChartCutoff I F V)

/-- The **localization** of a real functional `T` on bundle tests by the bundle chart cutoff: the
tempered distribution `ψ T_v`, where `T_v` is the component `φ ↦ T (φ • v)` of `T` along `v : F` in
the chart and the frame (`Bundle.Trivialization.chartComponent`). -/
def localization (v : F) : (BundleTest I F V →L_c[ℝ] ℝ) →ₗ[ℝ] 𝓢'(E, ℂ) where
  toFun T := (C.trivialization.chartComponent C.chart C.contMDiffOn_chart C.source_subset T
    v).cutoffTempered C.cutoff
  map_add' T S := by
    rw [Bundle.Trivialization.chartComponent_add, cutoffTempered_add]
  map_smul' a T := by
    rw [Bundle.Trivialization.chartComponent_smul, cutoffTempered_smul]
    rfl

theorem localization_apply (v : F) (T : BundleTest I F V →L_c[ℝ] ℝ) :
    C.localization v T = (C.trivialization.chartComponent C.chart C.contMDiffOn_chart
      C.source_subset T v).cutoffTempered C.cutoff :=
  (rfl)

/-- The localization `ψ T_v`, paired with a Schwartz function `f`, is the value of `T` on the
extension through the chart and the frame of `τ • v`, for any real test function `τ` on the chart
target equal to `ψ f`. -/
theorem localization_apply_of_forall (v : F) (T : BundleTest I F V →L_c[ℝ] ℝ) {f : 𝓢(E, ℂ)}
    {τ : 𝓓(⟨C.chart.target, C.chart.open_target⟩, ℝ)} (hτ : ∀ y, (τ y : ℂ) = C.cutoff y * f y) :
    C.localization v T f = (T (C.trivialization.chartTestCLM C.chart C.contMDiffOn_chart
      C.source_subset (TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ v) τ)) :
        ℂ) := by
  rw [localization_apply, cutoffTempered_apply _ _ (χ := TestFunction.postcompCLM (𝕜 := ℝ)
    ofRealCLM τ) fun y ↦ by simpa using hτ y, complexPairing_postcompCLM_ofRealCLM,
    Bundle.Trivialization.chartComponent_apply]

end Localization

end BundleChartCutoff

end TauCeti
