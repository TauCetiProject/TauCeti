/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Expanders.Bipartite.Basic
public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues
import TauCeti.Analysis.Matrix.Eigenvalues.HermitianDilation

/-!
# Simple bipartite graphs and the second singular value

Let `G` be a simple graph on `U ⊕ V` with no edge inside `U` and none inside `V`, whose adjacency
between a left vertex `u` and a right vertex `v` is the entry `biadjMatrix R u v` of the
biadjacency matrix of a bipartite multigraph `R : V × P → U × P`. Then the adjacency matrix of
`G` is the block matrix `[[0, B], [Bᵀ, 0]]`, whose sorted spectrum consists of the singular values
of `B`, zeros, and the negated singular values. With at least two left vertices, the second
largest adjacency eigenvalue is therefore the second singular value
(`TauCeti.secondSingularValue_eq_adjEigenvalues`). This is the symmetry of the bipartite spectrum.

## References

* Y. Zhao, *Graph Theory and Additive Combinatorics*, Cambridge University Press, 2023,
  Remark 3.1.23, p. 100.
-/

public section

open Matrix SimpleGraph

namespace TauCeti

variable {U V P : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype P]

/-- For a simple graph on `U ⊕ V` with no edge inside `U` or inside `V`, whose edges between the
two sides are counted by `biadjMatrix R`, and with at least two left vertices, the second singular
value of `R` is the second largest adjacency eigenvalue of the graph. -/
theorem secondSingularValue_eq_adjEigenvalues (G : SimpleGraph (U ⊕ V)) [DecidableRel G.Adj]
    (R : V × P → U × P) (hU : ∀ a b, ¬ G.Adj (Sum.inl a) (Sum.inl b))
    (hV : ∀ a b, ¬ G.Adj (Sum.inr a) (Sum.inr b))
    (hB : ∀ u v, biadjMatrix R u v = G.adjMatrix ℝ (Sum.inl u) (Sum.inr v))
    (hn : 2 ≤ Fintype.card U) :
    secondSingularValue R =
      adjEigenvalues G ⟨1, by rw [Fintype.card_sum]; omega⟩ := by
  have hA : G.adjMatrix ℝ = fromBlocks 0 (biadjMatrix R) (biadjMatrix R)ᴴ 0 := by
    ext (a | a) (b | b)
    · simp [hU]
    · rw [fromBlocks_apply₁₂, hB]
    · rw [fromBlocks_apply₂₁, conjTranspose_apply, star_trivial, hB]
      exact G.isSymm_adjMatrix.apply _ _
    · simp [hV]
  -- Rewrite the adjacency matrix, carrying its Hermitian proof along.
  have key : ∀ (M : Matrix (U ⊕ V) (U ⊕ V) ℝ) (hM : M.IsHermitian),
      M = fromBlocks 0 (biadjMatrix R) (biadjMatrix R)ᴴ 0 →
        hM.eigenvalues₀ ⟨1, by rw [Fintype.card_sum]; omega⟩ = secondSingularValue R := by
    rintro M hM rfl
    rw [hM.eigenvalues₀_fromBlocks_zero, secondSingularValue_def,
      LinearMap.singularValues_of_finrank_le _ (i := Fintype.card (U ⊕ V) - 1 - 1)
        (by rw [finrank_euclideanSpace, Fintype.card_sum]; omega), sub_zero]
  rw [adjEigenvalues_def]
  exact (key _ (G.isHermitian_adjMatrix ℝ) hA).symm

end TauCeti
