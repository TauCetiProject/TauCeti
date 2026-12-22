/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Rank.Block

/-!
# The rank of `θ I - A` for an adjacency matrix `A`

For a simple graph `G` on a finite vertex type with adjacency matrix `A` over a field, the rank
of `θ I - A` is the codimension of the eigenspace of `A` for `θ`. This file collects how this
rank behaves under graph isomorphisms and disjoint unions.

## Main statements

* `SimpleGraph.one_le_rank_smul_one_sub_adjMatrix`: for `θ ≠ 0` and a nonempty vertex type,
  `θ I - A` has positive rank.
* `SimpleGraph.Iso.rank_smul_one_sub_adjMatrix`: isomorphic graphs have the same rank of
  `θ I - A`.
* `SimpleGraph.rank_smul_one_sub_adjMatrix_sum`: the rank of `θ I - A` is additive over disjoint
  unions.
-/

public section

open Matrix

namespace SimpleGraph

/-- For `θ ≠ 0` on a nonempty vertex type, `θ I - A` has positive rank. -/
theorem one_le_rank_smul_one_sub_adjMatrix {V K : Type*} [Finite V] [DecidableEq V] [Field K]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {θ : K} (hθ : θ ≠ 0) :
    1 ≤ (θ • (1 : Matrix V V K) - G.adjMatrix K).rank := by
  obtain ⟨v⟩ := ‹Nonempty V›
  by_contra h
  have h0 : θ • (1 : Matrix V V K) - G.adjMatrix K = 0 := rank_eq_zero_iff.1 (by omega)
  have h0 := congrFun (congrFun h0 v) v
  exact hθ (by simpa using h0)

/-- Isomorphic graphs have the same rank of `θ I - A`. -/
theorem Iso.rank_smul_one_sub_adjMatrix {V W K : Type*} [DecidableEq V] [DecidableEq W]
    [Field K] {G : SimpleGraph V} {G' : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel G'.Adj] (e : G ≃g G') (θ : K) :
    (θ • (1 : Matrix V V K) - G.adjMatrix K).rank =
      (θ • (1 : Matrix W W K) - G'.adjMatrix K).rank := by
  rw [← e.reindex_adjMatrix (α := K), ← rank_reindex (e : V ≃ W) (e : V ≃ W)]
  rw [← coe_reindexLinearEquiv K K, map_sub, map_smul, coe_reindexLinearEquiv, reindex_apply,
    submatrix_one_equiv]

/-- The rank of `θ I - A` is additive over disjoint unions. -/
theorem rank_smul_one_sub_adjMatrix_sum {V W K : Type*} [Finite V] [DecidableEq V]
    [Finite W] [DecidableEq W] [Field K] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G ⊕g H).Adj] (θ : K) :
    (θ • (1 : Matrix (V ⊕ W) (V ⊕ W) K) - (G ⊕g H).adjMatrix K).rank =
      (θ • (1 : Matrix V V K) - G.adjMatrix K).rank +
        (θ • (1 : Matrix W W K) - H.adjMatrix K).rank := by
  rw [adjMatrix_sum, ← fromBlocks_one, ← rank_fromBlocks_zero₁₂_zero₂₁]
  simp only [fromBlocks_smul, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, smul_zero, neg_zero,
    add_zero]

end SimpleGraph
