/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.MultiDigraph.AdjMatrix
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix

/-!
# The random walk matrix of a multidigraph

The random walk matrix `G.randomWalkMatrix K` of a multidigraph `G` is the transition matrix of
the random walk that moves from a vertex `u` along a uniformly chosen out-edge of `u`: its
`(u, v)` entry is the number of edges from `u` to `v` divided by the out-degree of `u`. A vertex
without out-edges is made absorbing, so its row is the corresponding row of the identity matrix.
With this convention the random walk matrix is row-stochastic for every multidigraph
(`TauCeti.MultiDigraph.randomWalkMatrix_mem_rowStochastic`).

For a multidigraph that is regular of positive degree `r` the random walk matrix is the adjacency
matrix scaled by `r⁻¹` (`TauCeti.MultiDigraph.IsRegularOfDegree.randomWalkMatrix_eq_smul`), and
for every regular multidigraph it is doubly stochastic
(`TauCeti.MultiDigraph.IsRegularOfDegree.randomWalkMatrix_mem_doublyStochastic`): since every
vertex also has in-degree `r`, the uniform distribution is stationary.

## References

* S. Vadhan, *Pseudorandomness*, Foundations and Trends in Theoretical Computer Science 7 (2012),
  Section 2.4 (the random-walk transition matrix of a regular directed multigraph).
-/

public section

open Finset Matrix

namespace TauCeti

namespace MultiDigraph

variable {V E : Type*} (G : MultiDigraph V E) [Fintype E] [DecidableEq V] (K : Type*)

/-- The random walk matrix of a multidigraph: its `(u, v)` entry is the number of edges from `u`
to `v` divided by the out-degree of `u`. A row whose vertex has no out-edges is the
corresponding row of the identity matrix, so that the walk stays at such a vertex. -/
def randomWalkMatrix [DivisionSemiring K] : Matrix V V K :=
  Matrix.of fun u v ↦
    if G.outDegree u = 0 then (if u = v then 1 else 0) else G.adjMatrix K u v / G.outDegree u

variable {G K}

theorem randomWalkMatrix_apply_of_outDegree_ne_zero [DivisionSemiring K] {u : V}
    (hu : G.outDegree u ≠ 0) (v : V) :
    G.randomWalkMatrix K u v = G.adjMatrix K u v / G.outDegree u := by
  simp [randomWalkMatrix, hu]

theorem randomWalkMatrix_apply_of_outDegree_eq_zero [DivisionSemiring K] {u : V}
    (hu : G.outDegree u = 0) (v : V) :
    G.randomWalkMatrix K u v = if u = v then 1 else 0 := by
  simp [randomWalkMatrix, hu]

/-- Every entry of the random walk matrix is nonnegative. -/
theorem randomWalkMatrix_nonneg [Semifield K] [LinearOrder K] [IsStrictOrderedRing K]
    (u v : V) : 0 ≤ G.randomWalkMatrix K u v := by
  by_cases hu : G.outDegree u = 0
  · rw [randomWalkMatrix_apply_of_outDegree_eq_zero hu]
    split_ifs <;> simp
  · rw [randomWalkMatrix_apply_of_outDegree_ne_zero hu, adjMatrix_apply]
    positivity

section Fintype

variable [Fintype V]

/-- Every row of the random walk matrix sums to one. -/
theorem sum_randomWalkMatrix_row [DivisionSemiring K] [CharZero K] (u : V) :
    ∑ v, G.randomWalkMatrix K u v = 1 := by
  by_cases hu : G.outDegree u = 0
  · simp [randomWalkMatrix_apply_of_outDegree_eq_zero hu]
  · simp only [randomWalkMatrix_apply_of_outDegree_ne_zero hu, ← sum_div, sum_adjMatrix_row]
    exact div_self (Nat.cast_ne_zero.2 hu)

/-- The random walk matrix is row-stochastic. -/
theorem randomWalkMatrix_mem_rowStochastic [Semifield K] [LinearOrder K]
    [IsStrictOrderedRing K] : G.randomWalkMatrix K ∈ rowStochastic K V :=
  mem_rowStochastic_iff_sum.2 ⟨randomWalkMatrix_nonneg, sum_randomWalkMatrix_row⟩

end Fintype

variable {r : ℕ}

/-- The random walk matrix of a multidigraph that is regular of positive degree `r` is its
adjacency matrix scaled by `r⁻¹`. -/
theorem IsRegularOfDegree.randomWalkMatrix_eq_smul [DivisionSemiring K]
    (h : G.IsRegularOfDegree r) (hr : r ≠ 0) :
    G.randomWalkMatrix K = (r : K)⁻¹ • G.adjMatrix K := by
  refine Matrix.ext fun u v ↦ ?_
  rw [randomWalkMatrix_apply_of_outDegree_ne_zero (h.outDegree_eq u ▸ hr), h.outDegree_eq,
    Matrix.smul_apply, smul_eq_mul]
  exact (div_eq_mul_inv _ _).trans ((Nat.cast_commute r _).inv_left₀.eq.symm)

/-- The random walk matrix of a multidigraph that is regular of degree `0` is the identity. -/
theorem IsRegularOfDegree.randomWalkMatrix_eq_one [DivisionSemiring K]
    (h : G.IsRegularOfDegree 0) : G.randomWalkMatrix K = 1 := by
  refine Matrix.ext fun u v ↦ ?_
  rw [randomWalkMatrix_apply_of_outDegree_eq_zero (h.outDegree_eq u), Matrix.one_apply]

variable [Fintype V]

/-- Every column of the random walk matrix of a regular multidigraph sums to one. -/
theorem IsRegularOfDegree.sum_randomWalkMatrix_col [DivisionSemiring K] [CharZero K]
    (h : G.IsRegularOfDegree r) (v : V) : ∑ u, G.randomWalkMatrix K u v = 1 := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp [randomWalkMatrix_apply_of_outDegree_eq_zero (h.outDegree_eq _)]
  · simp only [h.randomWalkMatrix_eq_smul hr, Matrix.smul_apply, smul_eq_mul, ← mul_sum,
      sum_adjMatrix_col, h.inDegree_eq]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 hr)

/-- The random walk matrix of a regular multidigraph is doubly stochastic. -/
theorem IsRegularOfDegree.randomWalkMatrix_mem_doublyStochastic [Semifield K] [LinearOrder K]
    [IsStrictOrderedRing K] (h : G.IsRegularOfDegree r) :
    G.randomWalkMatrix K ∈ doublyStochastic K V :=
  mem_doublyStochastic_iff_sum.2
    ⟨randomWalkMatrix_nonneg, sum_randomWalkMatrix_row, h.sum_randomWalkMatrix_col⟩

end MultiDigraph

end TauCeti
