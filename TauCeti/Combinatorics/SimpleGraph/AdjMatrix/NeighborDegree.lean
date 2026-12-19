/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Combinatorics.SimpleGraph.Finite

/-!
# The adjacency matrix and the degrees of neighbours

Let `G` be a finite simple graph with adjacency matrix `A`, and write `d(u)` for the degree of a
vertex `u`. For every vector `x` over a linearly ordered semiring,
`‖A x‖² ≤ ∑_v x_v² ∑_{u ∼ v} d(u)`: the norm of `A x` is controlled by the degree sums over the
neighbourhoods. This is the common first step of the upper bounds on the largest adjacency
eigenvalue of Nosal (`SimpleGraph.CliqueFree.largestEigenvalue_le_sqrt`) and of Hong
(`SimpleGraph.Connected.largestEigenvalue_le_hong`), which bound the sums `∑_{u ∼ v} d(u)`.

## Main statements

* `SimpleGraph.adjMatrix_mulVec_dotProduct_adjMatrix_mulVec_le_sum_sq_mul_sum_degree`:
  `‖A x‖² ≤ ∑_v x_v² ∑_{u ∼ v} d(u)`.

## References

* Z. Stanić, *Inequalities for Graph Eigenvalues*, LMS Lecture Note Series 423, Cambridge
  University Press (2015), proofs of Corollary 2.22, p. 45, and Theorem 2.38, p. 55.
-/


public section

open Finset Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- For every vector `x` over a linearly ordered semiring, the adjacency matrix `A` of a finite
simple graph satisfies `‖A x‖² ≤ ∑_v x_v² ∑_{u ∼ v} d(u)`, where `d(u)` is the degree of `u`. -/
theorem adjMatrix_mulVec_dotProduct_adjMatrix_mulVec_le_sum_sq_mul_sum_degree {R : Type*}
    [Semiring R] [LinearOrder R] [IsStrictOrderedRing R] [ExistsAddOfLE R] (x : V → R) :
    (G.adjMatrix R *ᵥ x) ⬝ᵥ (G.adjMatrix R *ᵥ x) ≤
      ∑ v, x v ^ 2 * ∑ u ∈ G.neighborFinset v, (G.degree u : R) := by
  -- Cauchy-Schwarz over each neighbourhood, then an exchange of the double sum.
  calc (G.adjMatrix R *ᵥ x) ⬝ᵥ (G.adjMatrix R *ᵥ x)
      = ∑ u, (∑ v ∈ G.neighborFinset u, x v) ^ 2 := by
        simp only [dotProduct, adjMatrix_mulVec_apply, sq]
    _ ≤ ∑ u, ∑ v ∈ G.neighborFinset u, (G.degree u : R) * x v ^ 2 := by
        gcongr with u
        rw [← mul_sum, ← card_neighborFinset_eq_degree]
        exact sq_sum_le_card_mul_sum_sq
    _ = ∑ v, x v ^ 2 * ∑ u ∈ G.neighborFinset v, (G.degree u : R) := by
        rw [G.sum_neighborFinset_comm]
        simp_rw [mul_sum]
        exact sum_congr rfl fun v _ ↦ sum_congr rfl fun u _ ↦ Nat.cast_comm _ _


/-- The degrees of the neighbours of `v` add up to `2m - n + 1` minus the sum of `d(u) - 1`
over the vertices `u` outside the closed neighbourhood of `v`. -/
theorem sum_neighborFinset_degree_add_sum_compl [DecidableEq V] (v : V) :
    ∑ u ∈ G.neighborFinset v, (G.degree u : ℝ) +
        ∑ u ∈ (insert v (G.neighborFinset v))ᶜ, ((G.degree u : ℝ) - 1) =
      2 * #G.edgeFinset - Fintype.card V + 1 := by
  have hsum : ∑ u, (G.degree u : ℝ) = 2 * #G.edgeFinset := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hcard : (#(insert v (G.neighborFinset v))ᶜ : ℝ) = Fintype.card V - (G.degree v + 1) := by
    rw [card_compl, Nat.cast_sub (card_le_univ _),
      card_insert_of_notMem (G.notMem_neighborFinset_self v), card_neighborFinset_eq_degree,
      Nat.cast_succ]
  rw [← sum_add_sum_compl (insert v (G.neighborFinset v)),
    sum_insert (G.notMem_neighborFinset_self v)] at hsum
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, hcard]
  linarith

end SimpleGraph
