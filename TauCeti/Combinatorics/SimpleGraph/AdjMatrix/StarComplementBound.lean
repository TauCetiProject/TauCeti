/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Rank.Block
import TauCeti.LinearAlgebra.Matrix.Rank.Hadamard

set_option warningAsError false  -- bp: skeleton only

/-!
# The star complement bound

Let `G` be a finite simple graph on `n` vertices with adjacency matrix `A`, let `θ` be a real
number with `θ ≠ 0` and `θ ≠ -1`, and let `t` be the rank of `M = θ I - A`. Then
`2 n ≤ t (t + 1)`, unless `θ = 1` and `G` is `K₂` or `K₂ ⊕ K₂`. Since `t` is the size of the
complement of a star set for `θ`, this is the bound of Bell and Rowlinson on star complements.

The proof is a strong induction on `n`. If the linear map `α ↦ M diag(α) M` is injective, a
rank bound for entrywise squares gives `2 n ≤ t (t + 1)`. Otherwise a nonzero kernel vector `α`
satisfies two local equations at every vertex, and these force `θ = 1` and an isolated edge in
`G`; removing it lowers `n` by `2` and `t` by `1`.

## Main statements

* `SimpleGraph.two_mul_card_le_rank_mul_or`: the bound `2 n ≤ t (t + 1)` with its two exceptions.

## References

* F. K. Bell, P. Rowlinson, *On the multiplicities of graph eigenvalues*, Bull. London Math.
  Soc. 35 (2003).
-/

public section

open Finset Matrix

/-- If `α ↦ A diag(α) Aᵀ` is injective, then `2 |n| ≤ rk A (rk A + 1)`. -/
-- bp: deps
theorem Matrix.two_mul_card_le_rank_mul_of_mul_diagonal_mul_transpose {m n K : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] [Field K] (A : Matrix m n K) (h2 : (2 : K) ≠ 0)
    (h : ∀ α : n → K, A * diagonal α * Aᵀ = 0 → α = 0) :
    2 * Fintype.card n ≤ A.rank * (A.rank + 1) := by
  sorry

namespace SimpleGraph

/-- Two local equations for a nonzero vertex weighting force `θ = 1` and an isolated edge. -/
theorem eq_one_and_exists_isolated_edge {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {θ : ℝ} {α : V → ℝ} (hα : α ≠ 0) (hθ : θ ≠ 0)
    (h1 : ∀ u, ∑ v ∈ G.neighborFinset u, α v = -θ ^ 2 * α u)
    (h2 : ∀ u, ∑ v ∈ G.neighborFinset u, α v ^ 2 = θ * α u ^ 2) :
    θ = 1 ∧ ∃ a b, G.Adj a b ∧ (∀ x, G.Adj a x → x = b) ∧ (∀ x, G.Adj b x → x = a) := by
  sorry

/-- The diagonal entries of `M diag(α) M` give the first local equation. -/
theorem sum_neighborFinset_eq_of_mul_diagonal_mul_eq_zero {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {θ : ℝ} {α : V → ℝ}
    (hN : (θ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ) * diagonal α *
      (θ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ) = 0) (u : V) :
    ∑ v ∈ G.neighborFinset u, α v = -θ ^ 2 * α u := by
  sorry

/-- A kernel vector of `α ↦ M diag(α) M` satisfies the second local equation. -/
-- bp: deps sum_neighborFinset_eq_of_mul_diagonal_mul_eq_zero
theorem sum_neighborFinset_sq_eq_of_mul_diagonal_mul_eq_zero {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {θ : ℝ} {α : V → ℝ}
    (hθ0 : θ ≠ 0) (hθ : θ ≠ -1)
    (hN : (θ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ) * diagonal α *
      (θ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ) = 0) (u : V) :
    ∑ v ∈ G.neighborFinset u, α v ^ 2 = θ * α u ^ 2 := by
  sorry

/-- For `θ ≠ 0` on a nonempty vertex type, `θ I - A` has positive rank. -/
theorem one_le_rank_smul_one_sub_adjMatrix {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {θ : ℝ} (hθ : θ ≠ 0) :
    1 ≤ (θ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).rank := by
  sorry

/-- Isomorphic graphs have the same rank of `θ I - A`. -/
theorem Iso.rank_smul_one_sub_adjMatrix {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {G' : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel G'.Adj] (e : G ≃g G') (θ : ℝ) :
    (θ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).rank =
      (θ • (1 : Matrix W W ℝ) - G'.adjMatrix ℝ).rank := by
  sorry

/-- The rank of `θ I - A` is additive over disjoint unions. -/
theorem rank_smul_one_sub_adjMatrix_sum {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] [DecidableRel (G ⊕g H).Adj] (θ : ℝ) :
    (θ • (1 : Matrix (V ⊕ W) (V ⊕ W) ℝ) - (G ⊕g H).adjMatrix ℝ).rank =
      (θ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).rank +
        (θ • (1 : Matrix W W ℝ) - H.adjMatrix ℝ).rank := by
  sorry

/-- A graph with no edge between `s` and `sᶜ` is the disjoint union of the induced graphs. -/
theorem nonempty_iso_sum_induce_compl {V : Type*} (G : SimpleGraph V) (s : Set V)
    (h : ∀ x ∈ s, ∀ y ∉ s, ¬ G.Adj x y) : Nonempty (G ≃g G.induce s ⊕g G.induce sᶜ) := by
  sorry

/-- An isolated edge `ab` splits off as a copy of `K₂`. -/
-- bp: deps nonempty_iso_sum_induce_compl
theorem nonempty_iso_top_sum_induce_of_isolated_edge {V : Type*} (G : SimpleGraph V) {a b : V}
    (hab : G.Adj a b) (ha : ∀ x, G.Adj a x → x = b) (hb : ∀ x, G.Adj b x → x = a) :
    Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2)) ⊕g G.induce ({a, b}ᶜ : Set V)) := by
  sorry

/-- A disjoint union with a graph on an empty vertex type is isomorphic to the first graph. -/
theorem nonempty_sum_iso_of_isEmpty {V W : Type*} [IsEmpty W] (G : SimpleGraph V)
    (H : SimpleGraph W) : Nonempty (G ⊕g H ≃g G) := by
  sorry

/-- **The star complement bound** (rank form). For `θ ∉ {0, -1}` and `t = rk (θ I - A)`,
`2 n ≤ t (t + 1)`, unless `θ = 1` and `G` is `K₂` or `K₂ ⊕ K₂`. -/
-- bp: main
-- bp: deps Matrix.two_mul_card_le_rank_mul_of_mul_diagonal_mul_transpose eq_one_and_exists_isolated_edge sum_neighborFinset_eq_of_mul_diagonal_mul_eq_zero sum_neighborFinset_sq_eq_of_mul_diagonal_mul_eq_zero one_le_rank_smul_one_sub_adjMatrix Iso.rank_smul_one_sub_adjMatrix rank_smul_one_sub_adjMatrix_sum nonempty_iso_top_sum_induce_of_isolated_edge nonempty_sum_iso_of_isEmpty
theorem two_mul_card_le_rank_mul_or {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {θ : ℝ} (hθ0 : θ ≠ 0) (hθ : θ ≠ -1) :
    2 * Fintype.card V ≤ (θ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).rank *
        ((θ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).rank + 1) ∨
      (θ = 1 ∧ (Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2))) ∨
        Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))))) := by
  sorry

end SimpleGraph
