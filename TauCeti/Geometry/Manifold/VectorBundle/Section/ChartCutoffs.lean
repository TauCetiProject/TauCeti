/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.ChartLocalization
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SmulLeft

/-!
# Bundle tests along chart cutoffs

Let `c` be a chart of `M` with smooth inverse, `t` a trivialization of a vector bundle over its
source and `ρ` a smooth function with compact support in the source. The *localization* of a bundle
test `s` by `ρ` is the test function `(ρ s) ∘ c⁻¹` on the chart target, read in `t`
(`Bundle.Trivialization.chartTestLocalizationCLM`). Extending it back through the chart gives `ρ s`
(`Bundle.Trivialization.chartTestCLM_chartTestLocalizationCLM`).

Let `(cᵢ, ρᵢ)` be chart cutoffs on `M` (`TauCeti.ChartCutoffs`) and `tᵢ` trivializations of the
atlas whose base sets contain the chart sources. The localization of a bundle test `Φ` to the
chart `cᵢ` is the test function `(ρᵢ Φ) ∘ cᵢ⁻¹` on the chart target, read in `tᵢ`; it is a
continuous linear map for the test topologies (`TauCeti.ChartCutoffs.localize`). Extending it back
through the chart gives `ρᵢ Φ` (`TauCeti.ChartCutoffs.chartTestCLM_localize`), and a bundle test
supported in a compact set `K` is the sum of these extensions over the cutoffs meeting `K`
(`TauCeti.ChartCutoffs.sum_chartTestCLM_localize`).

## Main declarations

* `Bundle.Trivialization.chartTestLocalizationCLM`: the localization of bundle tests by a function
  with compact support in a chart source, and
  `Bundle.Trivialization.chartTestCLM_chartTestLocalizationCLM`: its chart extension is `ρ s`.
* `TauCeti.ChartCutoffs.localize`: the localization of bundle tests to a chart target.
* `TauCeti.ChartCutoffs.chartTestCLM_localize`: its chart extension is `ρᵢ Φ`.
* `TauCeti.ChartCutoffs.sum_smulLeftCLM`: the cutoffs meeting a compact set `K` decompose every
  bundle test supported in `K`.
* `TauCeti.ChartCutoffs.sum_chartTestCLM_localize`: a bundle test supported in `K` is the sum of
  the chart extensions of its localizations to the charts whose cutoffs meet `K`.
-/

public noncomputable section

open Bundle Set TopologicalSpace ContMDiffSection
open scoped ContDiff Manifold Distributions

namespace Bundle.Trivialization

open TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsManifold I ∞ M]
  (t : Trivialization F (π F V)) [MemTrivializationAtlas t] (c : OpenPartialHomeomorph M E)
  (hc : ContMDiffOn 𝓘(ℝ, E) I ∞ c.symm c.target) (hct : c.source ⊆ t.baseSet)
  (ρ : C^∞⟮I, M; ℝ⟯) (hρc : HasCompactSupport ρ) (hρ : tsupport ρ ⊆ c.source)

/-- The **localization of bundle tests** by a smooth function `ρ` with compact support in the source
of the chart `c`: the bundle test `s` goes to the test function `y ↦ ρ (c⁻¹ y) t (s (c⁻¹ y))` on the
chart target, read in the frame `t`. It is `Bundle.Trivialization.chartLocalizationCLM` for the
compact set `c '' tsupport ρ`, with values in the test functions on the whole chart target. -/
def chartTestLocalizationCLM : BundleTest I F V →L[ℝ] 𝓓(⟨c.target, c.open_target⟩, F) :=
  TestFunction.ofSupportedInCLM ℝ (image_subset_iff.2 fun _ hz ↦ c.map_source (hρ hz)) ∘L
    t.chartLocalizationCLM c hc hct ρ
      ⟨c '' tsupport ρ, hρc.isCompact.image_of_continuousOn (c.continuousOn.mono hρ)⟩
      (image_subset_iff.2 fun _ hz ↦ c.map_source (hρ hz)) (mapsTo_image _ _)

theorem chartTestLocalizationCLM_apply_of_mem (s : BundleTest I F V) {y : E} (hy : y ∈ c.target) :
    t.chartTestLocalizationCLM c hc hct ρ hρc hρ s y =
      ρ (c.symm y) • (t ⟨c.symm y, s (c.symm y)⟩).2 := by
  simp [chartTestLocalizationCLM, chartLocalizationCLM_apply,
    t.chartLocalization_apply_of_mem _ _ _ _ _ _ _ _ hy]

theorem chartTestLocalizationCLM_apply_of_notMem (s : BundleTest I F V) {y : E}
    (hy : y ∉ c.target) : t.chartTestLocalizationCLM c hc hct ρ hρc hρ s y = 0 := by
  simp [chartTestLocalizationCLM, chartLocalizationCLM_apply,
    t.chartLocalization_apply_of_notMem _ _ _ _ _ _ _ _ hy]

/-- A bundle test vanishing wherever `ρ` does not has zero localization by `ρ`. -/
theorem chartTestLocalizationCLM_eq_zero {s : BundleTest I F V} (hs : ∀ x, ρ x ≠ 0 → s x = 0) :
    t.chartTestLocalizationCLM c hc hct ρ hρc hρ s = 0 := by
  ext y
  by_cases hy : y ∈ c.target
  · rw [chartTestLocalizationCLM_apply_of_mem _ _ _ _ _ _ _ _ hy]
    by_cases hz : ρ (c.symm y) = 0
    · simp [hz]
    have hb := hct (c.map_target hy)
    have h0 := t.apply_mk_symm hb 0
    rw [← symmL_apply (R := ℝ) _ hb, map_zero] at h0
    simp [hs _ hz, h0]
  · simp [chartTestLocalizationCLM_apply_of_notMem _ _ _ _ _ _ _ _ hy]

/-- Extending the localization of `s` by `ρ` back through the chart and the frame gives `ρ s`. -/
theorem chartTestCLM_chartTestLocalizationCLM [T2Space M]
    (hc' : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source) (s : BundleTest I F V) :
    t.chartTestCLM c hc' hct (t.chartTestLocalizationCLM c hc hct ρ hρc hρ s) =
      BundleTest.smulLeftCLM ρ s := by
  refine BundleTest.ext fun x ↦ ?_
  rw [coe_chartTestCLM, BundleTest.smulLeftCLM_apply, chartTestLocalizationCLM,
    ContinuousLinearMap.comp_apply, TestFunction.coe_ofSupportedInCLM, chartLocalizationCLM_apply,
    chartTestSection_chartLocalization _ _ _ _ _ _ _ _ hc' hρ, ContMDiffSection.smul_apply]

end Bundle.Trivialization

namespace TauCeti.ChartCutoffs

open BundleTest (smulLeftCLM smulLeftCLM_apply)

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsManifold I ∞ M]
  {ι : Type*} (A : ChartCutoffs I M ⊤ ι)
  (t : ι → Trivialization F (π F V)) [∀ i, MemTrivializationAtlas (t i)]
  (ht : ∀ i, (A.chart i).source ⊆ (t i).baseSet)

/-- The **localization** `Φ ↦ (ρᵢ Φ) ∘ cᵢ⁻¹` of bundle tests to the target of the chart `cᵢ`, read
in the trivialization `tᵢ`, for the cutoff `ρᵢ`
(`Bundle.Trivialization.chartTestLocalizationCLM`). -/
def localize (i : ι) :
    BundleTest I F V →L[ℝ] 𝓓(⟨(A.chart i).target, (A.chart i).open_target⟩, F) :=
  (t i).chartTestLocalizationCLM (A.chart i) (A.contMDiffOn_chart_symm i) (ht i) (A.cutoff i)
    (hasCompactSupport_def.2 (A.isCompact_tsupport i)) (A.tsupport_subset i)

/-- The localization of `Φ` is the chart localization of the underlying section of `Φ`. -/
theorem localize_apply (i : ι) (Φ : BundleTest I F V) :
    A.localize t ht i Φ = TestFunction.ofSupportedIn (A.chartSupport_subset_target i)
      ((t i).chartLocalization (A.chart i) (A.contMDiffOn_chart_symm i) (ht i) (A.cutoff i)
        (A.chartSupport i) (A.chartSupport_subset_target i) (A.mapsTo_chartSupport i)
        ((BundleTest.ofCompactlySupported I F V).symm Φ).val) := by
  ext y
  rw [localize, TestFunction.coe_ofSupportedIn]
  by_cases hy : y ∈ (A.chart i).target
  · rw [(t i).chartTestLocalizationCLM_apply_of_mem _ _ _ _ _ _ _ hy,
      (t i).chartLocalization_apply_of_mem _ _ _ _ _ _ _ _ hy]
  · rw [(t i).chartTestLocalizationCLM_apply_of_notMem _ _ _ _ _ _ _ hy,
      (t i).chartLocalization_apply_of_notMem _ _ _ _ _ _ _ _ hy]

omit [LocallyCompactSpace E] in
/-- A cutoff not meeting a compact set `K` kills every bundle test supported in `K`. -/
theorem smulLeftCLM_eq_zero {K : Set M} {hK : IsCompact K} {i : ι} (hi : i ∉ A.meeting K hK)
    {Φ : BundleTest I F V} (hΦ : closure {x | Φ x ≠ 0} ⊆ K) : smulLeftCLM (A.cutoff i) Φ = 0 := by
  refine BundleTest.ext fun z ↦ ?_
  rw [smulLeftCLM_apply, BundleTest.zero_apply]
  by_cases hz : z ∈ closure {x | Φ x ≠ 0}
  · rw [A.cutoff_eq_zero hi (hΦ hz), zero_smul]
  · rw [Bundle.apply_eq_zero_of_notMem_closure hz, smul_zero]

omit [LocallyCompactSpace E] in
/-- The cutoffs meeting a compact set `K` decompose every bundle test supported in `K`. -/
theorem sum_smulLeftCLM {K : Set M} (hK : IsCompact K) {Φ : BundleTest I F V}
    (hΦ : closure {x | Φ x ≠ 0} ⊆ K) :
    ∑ i ∈ A.meeting K hK, smulLeftCLM (A.cutoff i) Φ = Φ :=
  BundleTest.sum_smulLeftCLM_eq_self _ fun _ hz ↦ A.sum_meeting_eq_one hK (hΦ hz)

variable [T2Space M]

/-- Extending the localization of `Φ` back through the chart gives `ρᵢ Φ`. -/
theorem chartTestCLM_localize (i : ι) (Φ : BundleTest I F V) :
    (t i).chartTestCLM (A.chart i) (A.contMDiffOn_chart i) (ht i) (A.localize t ht i Φ) =
      smulLeftCLM (A.cutoff i) Φ := by
  rw [localize, Bundle.Trivialization.chartTestCLM_chartTestLocalizationCLM]

/-- A localization to a chart whose cutoff does not meet a compact set `K` vanishes on the bundle
tests supported in `K`. -/
theorem localize_eq_zero {K : Set M} {hK : IsCompact K} {i : ι} (hi : i ∉ A.meeting K hK)
    {Φ : BundleTest I F V} (hΦ : closure {x | Φ x ≠ 0} ⊆ K) : A.localize t ht i Φ = 0 :=
  (t i).chartTestCLM_injective _ (A.contMDiffOn_chart i) (ht i) <| by
    rw [A.chartTestCLM_localize, A.smulLeftCLM_eq_zero hi hΦ, map_zero]

/-- A bundle test supported in a compact set `K` is the sum of the chart extensions of its
localizations to the charts whose cutoffs meet `K`. -/
theorem sum_chartTestCLM_localize {K : Set M} (hK : IsCompact K) {Φ : BundleTest I F V}
    (hΦ : closure {x | Φ x ≠ 0} ⊆ K) :
    ∑ i ∈ A.meeting K hK,
      (t i).chartTestCLM (A.chart i) (A.contMDiffOn_chart i) (ht i) (A.localize t ht i Φ) = Φ := by
  simp_rw [A.chartTestCLM_localize]
  exact A.sum_smulLeftCLM hK hΦ

end TauCeti.ChartCutoffs
