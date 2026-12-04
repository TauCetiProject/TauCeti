/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity

/-!
# Chart cutoffs adapted to a finite bundle atlas

Let `A` be a finite bundle atlas of a fibre bundle over a Hausdorff manifold `M` modelled on a
finite-dimensional real normed space, so that `M` is compact. This file provides cutoffs in the
charts of `A` of the two kinds used to read sections of the bundle in these charts:

* `TauCeti.FiniteBundleAtlas.exists_sum_cutoffPullback_eq_one_and_tsupport_subset_image`: cutoffs
  `ψᵢ` supported in the chart images `A.image i` whose readings `ψᵢ ∘ eᵢ` on `M` add up to `1`,
  obtained from a smooth partition of unity subordinate to the chart domains, with smooth functions
  `ρᵢ` supported in the base sets of the trivializations and equal to `1` over the supports of the
  `ψᵢ`;
* `TauCeti.FiniteBundleAtlas.exists_eq_one_image_and_eq_one_dom`: cutoffs `φᵢ` equal to `1` on the
  chart images, with smooth functions `χᵢ` supported in the base sets of the trivializations and
  equal to `1` on the chart domains.
-/

public section

open Bundle Set
open scoped Manifold ContDiff Distributions

namespace TauCeti

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [T2Space M] [IsManifold 𝓘(ℝ, EM) ∞ M]
  {F : Type*} [TopologicalSpace F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] (A : FiniteBundleAtlas EM M F V)

namespace FiniteBundleAtlas

/-- **Chart cutoffs subordinate to a finite bundle atlas.** There are cutoffs `ψᵢ` supported in the
chart images `A.image i` whose readings `ψᵢ ∘ eᵢ` on `M` through the charts of `A` add up to `1`,
and smooth functions `ρᵢ` supported in the base sets of the trivializations of `A` and equal to `1`
over the supports of the `ψᵢ`. These are the source data of the Sobolev estimates for
pseudodifferential operators between bundles, read in the charts of `A`. -/
theorem exists_sum_cutoffPullback_eq_one_and_tsupport_subset_image :
    ∃ (ψ : ∀ i, 𝓓(⟨(A.chart i).target, (A.chart i).open_target⟩, ℝ))
      (ρ : Fin A.n → C^∞⟮𝓘(ℝ, EM), M; ℝ⟯),
      (∀ i, tsupport (ψ i) ⊆ A.image i) ∧
      (∀ x, ∑ i, (A.chart i).cutoffPullback (IsManifold.chart_mem_maximalAtlas _) (ψ i) 1 x = 1) ∧
      (∀ i, tsupport (ρ i) ⊆ (A.triv i).baseSet) ∧
      ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((A.chart i).symm y) = 1 := by
  have := A.compactSpace
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, EM)
    isClosed_univ A.dom A.isOpen_dom fun x _ ↦ mem_iUnion.2 (A.exists_mem_dom x)
  -- In chart `i`, the partition function `fᵢ`, supported in the chart domain, is the pullback of a
  -- cutoff `ψᵢ`.
  choose ψ hψ using fun i ↦ (A.chart i).exists_cutoffPullback_one_eq
    (IsManifold.chart_mem_maximalAtlas _)
    ((A.isCompact_closure_dom i).of_isClosed_subset (isClosed_tsupport _)
      ((hf i).trans subset_closure))
    ((hf i).trans (A.dom_subset_chart_source i))
  have hsupp (i : Fin A.n) : (A.chart i).symm '' tsupport (ψ i) ⊆ A.dom i := by
    rw [← OpenPartialHomeomorph.tsupport_cutoffPullback_one
      (IsManifold.chart_mem_maximalAtlas (A.center i)), hψ i]
    exact hf i
  choose ρ hρ hρψ using fun i ↦ (A.chart i).exists_tsupport_subset_eq_one
    (IsManifold.chart_mem_maximalAtlas _) (ψ i) (A.triv i).open_baseSet
    ((hsupp i).trans (A.dom_subset_baseSet i))
  refine ⟨ψ, ρ, fun i y hy ↦ ?_, fun x ↦ ?_, hρ, hρψ⟩
  · have hyt : y ∈ (A.chart i).target := (ψ i).tsupport_subset hy
    exact A.mem_image.2 ⟨_, hsupp i (mem_image_of_mem _ hy), (A.chart i).right_inv hyt⟩
  · rw [← f.sum_eq_one (mem_univ x), finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun i _ ↦ DFunLike.congr_fun (hψ i) x

/-- **Chart cutoffs equal to `1` on a finite bundle atlas.** There are cutoffs `φᵢ` in the charts of
`A` equal to `1` on the chart images `A.image i`, and smooth functions `χᵢ` supported in the base
sets of the trivializations of `A` and equal to `1` on the chart domains. Through them the readings
of a section in the charts of `A` agree with its chart coordinates on the chart images. -/
theorem exists_eq_one_image_and_eq_one_dom :
    ∃ (φ : ∀ i, 𝓓(⟨(A.chart i).target, (A.chart i).open_target⟩, ℝ))
      (χ : Fin A.n → C^∞⟮𝓘(ℝ, EM), M; ℝ⟯),
      (∀ i, ∀ y ∈ A.image i, φ i y = 1) ∧ (∀ i, tsupport (χ i) ⊆ (A.triv i).baseSet) ∧
        ∀ i, ∀ x ∈ A.dom i, χ i x = 1 := by
  -- A cutoff equal to `1` near the compact set `eᵢ(closure (dom i))`, supported where the inverse
  -- chart lands in the base set.
  choose φ _ hφ1 hφU using fun i ↦ TestFunction.exists_cutoff_tsupport_subset
    (Ω := ⟨(A.chart i).target, (A.chart i).open_target⟩) (n := ⊤)
    (A.isCompact_chart_image_closure_dom i)
    ((A.chart i).isOpen_inter_preimage_symm (A.triv i).open_baseSet)
    (A.chart_image_closure_dom_subset i) inter_subset_left
  have hφ (i : Fin A.n) : ∀ y ∈ A.image i, φ i y = 1 := fun y hy ↦
    (hφ1 i).self_of_nhdsSet y (A.image_subset_chart_image_closure_dom i hy)
  choose χ hχ hχφ using fun i ↦ (A.chart i).exists_tsupport_subset_eq_one
    (IsManifold.chart_mem_maximalAtlas _) (φ i) (A.triv i).open_baseSet
    (image_subset_iff.2 fun y hy ↦ (hφU i hy).2)
  refine ⟨φ, χ, hφ, hχ, fun i x hx ↦ ?_⟩
  have hy : A.chart i x ∈ A.image i := A.mem_image.2 ⟨x, hx, rfl⟩
  have h := hχφ i _ (subset_tsupport _ (by rw [Function.mem_support, hφ i _ hy]; exact one_ne_zero))
  rwa [(A.chart i).left_inv (A.dom_subset_chart_source i hx)] at h

end FiniteBundleAtlas

end TauCeti
