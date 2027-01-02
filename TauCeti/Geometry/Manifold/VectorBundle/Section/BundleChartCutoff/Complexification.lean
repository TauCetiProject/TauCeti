/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.BundleChartCutoff
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Complexification
import TauCeti.Topology.VectorBundle.Hom

/-!
# Section chart cutoffs of the complexified bundle

Let `V → M` be a smooth real vector bundle with model fibre `F` over a manifold modelled on `ℝⁿ`. A
section chart cutoff `C` for `V` (`TauCeti.SectionChartCutoff`) reads a distributional section `u`
of `V` as the tempered distributions `ψ u_v`, `v : F →L[ℝ] ℝ`
(`TauCeti.BundleChartCutoff.localization`). This file complexifies the frame of `C`: there is a
section chart cutoff `C'` for `ℂ ⊗ V`, with the same support and closed support on `M`, which reads
`1 ⊗ u` along `v : Complexification F →L[ℝ] ℝ` as `C` reads `u` along the restriction of `v` to `F`:

`C'.localization v (1 ⊗ u) = C.localization v|_F u`.

So estimates for the readings of distributional sections of complex bundles apply to real bundles.

## Main results

* `TauCeti.SectionChartCutoff.exists_complexification`: the section chart cutoff for `ℂ ⊗ V`.
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff TensorProduct Distributions CompactConvergenceCLM

namespace TauCeti.SectionChartCutoff

attribute [local instance] ContMDiffSection.ChartTestData.memTrivializationAtlas

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [LindelofSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]

omit [T2Space M] [LindelofSpace M] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] in
/-- Restricting to `V` the dual-density vector with coordinates `L` in the frame of
`Hom(ℂ ⊗ V, |Λ|)` induced by the complexification of a frame `e` of `V` gives the dual-density
vector with coordinates `L` restricted to `F`, in the frame of `Hom(V, |Λ|)` induced by `e`. -/
private theorem symmL_complexification_comp_oneTmulCLM
    (e : Trivialization F (π F V)) [MemTrivializationAtlas e]
    (d : Trivialization ℝ (π ℝ (DensityBundle 𝓘(ℝ, CoordinateSpace n) M)))
    [MemTrivializationAtlas d] {x : M} (hx : x ∈ e.baseSet)
    (L : Complexification F →L[ℝ] ℝ) :
    ((e.complexification.continuousLinearMap (.id ℝ) d).symmL ℝ x L).comp (oneTmulCLM (V x)) =
      (e.continuousLinearMap (.id ℝ) d).symmL ℝ x
        (L ∘L (Complexification.ofRealLI F).toContinuousLinearMap) := by
  rw [Trivialization.continuousLinearMap_symmL, Trivialization.continuousLinearMap_symmL]
  ext w
  simp only [ContinuousLinearMap.comp_apply, oneTmulCLM_apply,
    e.continuousLinearMapAt_complexification ℝ hx]
  congr 3
  ext <;> simp

/-- **Complexification of a section chart cutoff.** For a section chart cutoff `C` of a real bundle
`V` there is a section chart cutoff `C'` of `ℂ ⊗ V`, with the same support and closed support on
`M`, which reads the distributional section `1 ⊗ u` along `v` as `C` reads `u` along the restriction
of `v` to the real model fibre. -/
theorem exists_complexification (C : SectionChartCutoff n M F V) :
    ∃ C' : SectionChartCutoff n M (Complexification F) fun x ↦ ℂ ⊗[ℝ] V x,
      C'.support = C.support ∧ C'.tsupport = C.tsupport ∧
        ∀ (v : Complexification F →L[ℝ] ℝ)
          (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M F V),
          C'.localization v (BundleDistribution.oneTmulCLM u) =
            C.localization (v ∘L (Complexification.ofRealLI F).toContinuousLinearMap) u := by
  obtain ⟨⟨t, c, hc, hct⟩, hcs, ψ⟩ := C
  rename_i ht
  -- The frame of `Hom(V, |Λ|)` is induced by a frame `e` of `V` and a frame `d` of `|Λ|`.
  obtain ⟨e, d, he, hd, rfl⟩ : ∃ (e : Trivialization F (π F V))
      (d : Trivialization ℝ (π ℝ (DensityBundle 𝓘(ℝ, CoordinateSpace n) M)))
      (_ : MemTrivializationAtlas e) (_ : MemTrivializationAtlas d),
      t = e.continuousLinearMap (.id ℝ) d := by
    obtain ⟨⟨_, ⟨e, d, he, hd, rfl⟩, rfl⟩⟩ := ht
    exact ⟨e, d, he, hd, rfl⟩
  refine ⟨⟨⟨e.complexification.continuousLinearMap (.id ℝ) d, c, hc, by simpa using hct⟩,
    hcs, ψ⟩, Set.ext fun _ ↦ by simp only [BundleChartCutoff.mem_support],
    by simp only [BundleChartCutoff.tsupport_def], fun v u ↦ ?_⟩
  rw [BundleChartCutoff.localization_apply, BundleChartCutoff.localization_apply]
  congr 1
  ext φ
  rw [Trivialization.chartComponent_apply, Trivialization.chartComponent_apply,
    BundleDistribution.oneTmulCLM_apply]
  congr 2
  refine BundleTest.ext fun x ↦ ?_
  rw [BundleTest.precompCLM_apply]
  by_cases hx : x ∈ c.source
  · rw [Trivialization.chartTestCLM_apply_of_mem _ _ _ _ _ hx,
      Trivialization.chartTestCLM_apply_of_mem _ _ _ _ _ hx]
    exact symmL_complexification_comp_oneTmulCLM e d (hct hx).1 _
  · rw [Trivialization.chartTestCLM_apply_of_notMem _ _ _ _ _ hx,
      Trivialization.chartTestCLM_apply_of_notMem _ _ _ _ _ hx]
    exact ContinuousLinearMap.zero_comp _

end TauCeti.SectionChartCutoff
