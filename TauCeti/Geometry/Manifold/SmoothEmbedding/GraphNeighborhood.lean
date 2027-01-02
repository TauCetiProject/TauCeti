/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.Euclidean

/-!
# An embedding of a compact manifold and a compact neighbourhood of its image

A compact boundaryless manifold `M` embeds smoothly in some `ℝⁿ`
(`TauCeti.SmoothEmbedding.exists_nonempty_euclidean_of_compact`). Given also a nonempty open set `O`
of parameters, one compact subset of `O × ℝⁿ` is a neighbourhood of `{z} × e(M)` for some `z ∈ O`
(`TauCeti.exists_isSmoothEmbedding_compacts_forall_mem_interior`). So its interior meets the graph
of `e ∘ u` for every map `u` from `O` to `M`.
-/

public section

open Set TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

/-- **An embedding of a compact manifold and one compact set around all its graphs.** For a compact
boundaryless manifold `M` and a nonempty open set `O` of a finite-dimensional space `P`, there are a
smooth embedding `e` of `M` in a Euclidean space and a compact set `C ⊆ O × ℝⁿ` whose interior
contains `(z, e x)` for some `z ∈ O` and all `x ∈ M`. -/
theorem exists_isSmoothEmbedding_compacts_forall_mem_interior {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [I.Boundaryless] [CompactSpace M] [T2Space M] {O : Set P} (hO : IsOpen O) (hOne : O.Nonempty) :
    ∃ (n : ℕ) (e : M → EuclideanSpace ℝ (Fin n)) (C : Compacts (P × EuclideanSpace ℝ (Fin n))),
      Manifold.IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ e ∧
      (C : Set (P × EuclideanSpace ℝ (Fin n))) ⊆ O ×ˢ univ ∧
      ∃ z ∈ O, ∀ x, (z, e x) ∈ interior (C : Set (P × EuclideanSpace ℝ (Fin n))) := by
  have : ProperSpace P := FiniteDimensional.proper_real P
  obtain ⟨n, ⟨e⟩⟩ : ∃ n : ℕ, Nonempty (SmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      ∞ M (EuclideanSpace ℝ (Fin n))) := by
    cases isEmpty_or_nonempty M
    · exact ⟨0, ⟨.ofIsSmoothEmbedding (fun _ ↦ 0) ⟨Manifold.IsImmersionOfComplement.isImmersion
        (F := PUnit.{1}) fun x ↦ isEmptyElim x, .of_subsingleton _⟩⟩⟩
    · have := FiniteDimensional.of_locallyCompact_manifold (M := M) I
      exact SmoothEmbedding.exists_nonempty_euclidean_of_compact
  obtain ⟨z, hz⟩ := hOne
  obtain ⟨A, hA, hzA, hAO⟩ := exists_compact_subset hO hz
  obtain ⟨B, hB, heB⟩ := exists_compact_superset
    (isCompact_range e.isSmoothEmbedding.isEmbedding.continuous)
  refine ⟨n, e, ⟨A ×ˢ B, hA.prod hB⟩, e.isSmoothEmbedding,
    prod_mono hAO (subset_univ B), z, hz, fun x ↦ ?_⟩
  rw [Compacts.coe_mk, interior_prod_eq]
  exact ⟨hzA, heB (mem_range_self x)⟩

end TauCeti
