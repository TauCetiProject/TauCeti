/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.VectorBundle.Section.TestFunction

/-!
# Cutoffs read in the charts of a finite bundle atlas

Let `A` be a finite bundle atlas of a fibre bundle over a Hausdorff manifold modelled on a
finite-dimensional real normed space `E`. Readings of sections in the charts of `A` enter
estimates through cutoffs on the chart targets and smooth functions on the base supported in the
base sets of the trivializations. This file provides two families of them.

* Cutoffs `ψᵢ` supported in the chart images whose pullbacks to `M` add up to `1`, coming from a
  partition of unity subordinate to `A`, with smooth functions `ρᵢ` supported in the base sets and
  equal to `1` on the chart domains (`TauCeti.FiniteBundleAtlas.exists_cutoffs`).
* In each chart `i`, a cutoff `φ` on the chart target equal to `1` on the chart image, with a
  smooth function `χ` supported in the base set and equal to `1` on the chart domain
  (`TauCeti.FiniteBundleAtlas.exists_cutoff_eq_one`).

For a complex vector bundle over a manifold modelled on `ℝⁿ`, where the smooth function `ρ` equals
`1` the reading `ψ · (ρ ℓ(t s) ∘ e⁻¹)` of a section `s` in a chart of `A` is `ψ` times `ℓ` of the
chart coordinates of `s`
(`TauCeti.FiniteBundleAtlas.cutoffPushforwardSchwartz_cutoffFrameCoeff_apply`).

## Main results

* `TauCeti.FiniteBundleAtlas.exists_cutoffs`: cutoffs adding up to `1`, from a partition of unity.
* `TauCeti.FiniteBundleAtlas.exists_cutoff_eq_one`: a cutoff equal to `1` on a chart image.
* `TauCeti.FiniteBundleAtlas.cutoffPushforwardSchwartz_cutoffFrameCoeff_apply`: a cut-off chart
  reading of a section, where the cutoff on the base equals `1`.
-/

public section

open Bundle Set
open scoped ContDiff Manifold Distributions

namespace TauCeti

namespace FiniteBundleAtlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {G : Type*} [TopologicalSpace G] {X : M → Type*} [TopologicalSpace (TotalSpace G X)]
  [∀ x, TopologicalSpace (X x)] [FiberBundle G X] (A : FiniteBundleAtlas E M G X)

/-- **Cutoffs adding up to `1`.** Cutoffs read in the charts of a finite bundle atlas `A`, from a
partition of unity subordinate to it: they are supported in the chart images and their pullbacks
to `M` add up to `1`; and smooth functions supported in the base sets of the trivializations,
equal to `1` on the chart domains. -/
theorem exists_cutoffs :
    ∃ (ψ : ∀ i, 𝓓(⟨(A.chart i).target, (A.chart i).open_target⟩, ℝ))
      (ρ : Fin A.n → C^∞⟮𝓘(ℝ, E), M; ℝ⟯),
      (∀ i, tsupport (ψ i) ⊆ A.image i) ∧
      (∀ x, ∑ i, (A.chart i).cutoffPullback (IsManifold.chart_mem_maximalAtlas _) (ψ i) 1 x =
        1) ∧
      (∀ i, tsupport (ρ i) ⊆ (A.triv i).baseSet) ∧ ∀ i, ∀ x ∈ A.dom i, ρ i x = 1 := by
  have := A.compactSpace
  obtain ⟨σ, hσ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E)
    isClosed_univ A.dom A.isOpen_dom fun x _ ↦ A.iUnion_dom.symm ▸ mem_univ x
  choose ψ hψ hψσ using fun i ↦ (A.chart i).exists_testFunction_apply_eq
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (A.center i)))
    ((A.isCompact_closure_dom i).of_isClosed_subset (isClosed_tsupport _)
      ((hσ i).trans subset_closure)) ((hσ i).trans (A.dom_subset_chart_source i))
  choose θ hθ hθ1 _ hθb _ using fun i ↦
    (A.isCompact_closure_dom i).exists_contMDiff_one_nhds_tsupport_subset
      𝓘(ℝ, E) (A.triv i).open_baseSet (A.closure_dom_subset_baseSet i)
  refine ⟨ψ, fun i ↦ ⟨θ i, hθ i⟩,
    fun i ↦ (hψ i).trans fun y hy ↦ A.mem_image.2 (image_mono (hσ i) hy), fun x ↦ ?_, hθb,
    fun i x hx ↦ (hθ1 i).self_of_nhdsSet x (subset_closure hx)⟩
  -- The pullbacks of the cutoffs to `M` are the functions of the partition of unity.
  have h (i : Fin A.n) :
      (A.chart i).cutoffPullback (IsManifold.chart_mem_maximalAtlas _) (ψ i) 1 x = σ i x := by
    by_cases hx : x ∈ (A.chart i).source
    · rw [OpenPartialHomeomorph.cutoffPullback_one_apply_of_mem _ _ hx, hψσ i x hx]
    · rw [OpenPartialHomeomorph.cutoffPullback_apply_of_notMem _ _ _ hx,
        image_eq_zero_of_notMem_tsupport fun h ↦ hx (A.dom_subset_chart_source i (hσ i h))]
  simp only [h, ← finsum_eq_sum_of_fintype, σ.sum_eq_one (mem_univ x)]

/-- **A cutoff equal to `1` on a chart image.** A cutoff in the target of chart `i` of a finite
bundle atlas `A`, equal to `1` on the chart image, and a smooth function supported in the base set
of the trivialization of chart `i`, equal to `1` on the chart domain. -/
theorem exists_cutoff_eq_one (i : Fin A.n) :
    ∃ (φ : 𝓓(⟨(A.chart i).target, (A.chart i).open_target⟩, ℝ))
      (χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯),
      (∀ y ∈ A.image i, φ y = 1) ∧ tsupport χ ⊆ (A.triv i).baseSet ∧ ∀ x ∈ A.dom i, χ x = 1 := by
  obtain ⟨θ, hθ, hθ1, hθc, hθs, -⟩ :=
    (A.isCompact_closure_dom i).exists_contMDiff_one_nhds_tsupport_subset
      𝓘(ℝ, E) ((A.chart i).open_source.inter (A.triv i).open_baseSet)
      fun x hx ↦ ⟨A.closure_dom_subset_source i hx, A.closure_dom_subset_baseSet i hx⟩
  obtain ⟨φ, -, hφ⟩ := (A.chart i).exists_testFunction_apply_eq
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (A.center i)))
    (ψ := ⟨θ, hθ⟩) hθc (hθs.trans inter_subset_left)
  have h1 : ∀ x ∈ A.dom i, θ x = 1 := fun x hx ↦ hθ1.self_of_nhdsSet x (subset_closure hx)
  refine ⟨φ, ⟨θ, hθ⟩, fun y hy ↦ ?_, hθs.trans inter_subset_right, h1⟩
  obtain ⟨x, hx, rfl⟩ := A.mem_image.1 hy
  exact (hφ x (A.dom_subset_chart_source i hx)).trans (h1 x hx)

end FiniteBundleAtlas

/-! ### Cut-off chart readings of sections -/

namespace FiniteBundleAtlas

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  (A : FiniteBundleAtlas (CoordinateSpace n) M V E)

/-- Where the smooth function `ρ` equals `1`, the reading `ψ · (ρ ℓ(t s) ∘ e⁻¹)` of a section `s`
in chart `i` of `A` is `ψ` times `ℓ` of the chart coordinates of `s`. -/
theorem cutoffPushforwardSchwartz_cutoffFrameCoeff_apply (i : Fin A.n)
    (ψ : 𝓓(⟨(A.chart i).target, (A.chart i).open_target⟩, ℝ))
    {ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hρ : tsupport ρ ⊆ (A.triv i).baseSet)
    (ℓ : V →L[ℂ] ℂ) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) {y : CoordinateSpace n}
    (hy : ρ ((A.chart i).symm y) = 1) :
    (A.chart i).cutoffPushforwardSchwartz (IsManifold.chart_mem_maximalAtlas _) ψ
        ((A.triv i).cutoffFrameCoeff ρ hρ ℓ u) y = ψ y • ℓ (A.coord i u y) := by
  have hb : (A.chart i).symm y ∈ (A.triv i).baseSet :=
    hρ (subset_tsupport _ (by rw [Function.mem_support, hy]; exact one_ne_zero))
  rw [OpenPartialHomeomorph.cutoffPushforwardSchwartz_apply,
    Bundle.Trivialization.cutoffFrameCoeff_apply, hy, one_smul,
    Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℂ _ hb, coord_def]

end FiniteBundleAtlas

end TauCeti
