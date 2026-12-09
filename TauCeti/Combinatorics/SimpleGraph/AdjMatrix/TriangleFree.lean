/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues
public import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# The largest eigenvalue of a triangle-free graph

Let `G` be a finite simple graph with `m` edges and adjacency matrix `A`. If `G` has no triangle,
then `‖A x‖² ≤ m ‖x‖²` for every vector `x`, because the neighbourhood of each vertex is an
independent set. At an eigenvector for the largest eigenvalue `θ₁` this gives Nosal's bound
`θ₁ ≤ √m`.

## Main statements

* `SimpleGraph.CliqueFree.adjMatrix_mulVec_dotProduct_adjMatrix_mulVec_le`: a triangle-free graph
  has `‖A x‖² ≤ m ‖x‖²`.
* `SimpleGraph.CliqueFree.largestEigenvalue_le_sqrt`: **Nosal's bound**, a triangle-free graph
  on a nonempty vertex type has `θ₁ ≤ √m`.

## References

* Z. Stanić, *Inequalities for Graph Eigenvalues*, LMS Lecture Note Series 423, Cambridge
  University Press, 2015, Theorem 2.38, p. 55.
-/

public section

open Finset Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableEq V] in
/-- In a triangle-free graph with `m` edges, the adjacency matrix satisfies
`‖A x‖² ≤ m ‖x‖²` for every vector `x` over a linearly ordered semiring. -/
theorem CliqueFree.adjMatrix_mulVec_dotProduct_adjMatrix_mulVec_le {R : Type*} [Semiring R]
    [LinearOrder R] [IsStrictOrderedRing R] [ExistsAddOfLE R] (hG : G.CliqueFree 3) (x : V → R) :
    (G.adjMatrix R *ᵥ x) ⬝ᵥ (G.adjMatrix R *ᵥ x) ≤ #G.edgeFinset * (x ⬝ᵥ x) := by
  -- Cauchy-Schwarz over each neighbourhood, an exchange of the double sum, and the degree-sum
  -- bound for the independent neighbourhood of each vertex.
  calc (G.adjMatrix R *ᵥ x) ⬝ᵥ (G.adjMatrix R *ᵥ x)
      = ∑ u, (∑ v ∈ G.neighborFinset u, x v) ^ 2 := by
        simp only [dotProduct, adjMatrix_mulVec_apply, sq]
    _ ≤ ∑ u, ∑ v ∈ G.neighborFinset u, (G.degree u : R) * x v ^ 2 := by
        gcongr with u
        rw [← mul_sum, ← card_neighborFinset_eq_degree]
        exact sq_sum_le_card_mul_sum_sq
    _ = ∑ v, x v ^ 2 * ∑ u ∈ G.neighborFinset v, (G.degree u : R) := by
        simp_rw [mul_sum]
        refine (sum_comm' (t' := univ) (s' := fun v ↦ G.neighborFinset v)
          fun u v ↦ by simp [adj_comm]).trans ?_
        exact sum_congr rfl fun v _ ↦ sum_congr rfl fun u _ ↦ Nat.cast_comm _ _
    _ ≤ ∑ v, x v ^ 2 * (#G.edgeFinset : R) := by
        refine sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have hv : G.IsIndepSet (G.neighborFinset v : Set V) := by
          simpa only [coe_neighborFinset] using G.isIndepSet_neighborSet_of_triangleFree hG v
        exact_mod_cast hv.sum_degree_le_card_edgeFinset
    _ = #G.edgeFinset * (x ⬝ᵥ x) := by
        rw [← sum_mul, Nat.cast_comm]
        simp only [dotProduct, sq]

/-- **Nosal's bound.** A triangle-free graph with `m` edges has `θ₁ ≤ √m`. -/
theorem CliqueFree.largestEigenvalue_le_sqrt [Nonempty V] (hG : G.CliqueFree 3) :
    largestEigenvalue G ≤ √(G.edgeFinset.card) := by
  obtain ⟨x, hx0, hx⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.1
    (G.adjEigenvalues_mem_spectrum ⟨0, Fintype.card_pos⟩)
  rw [← largestEigenvalue_def] at hx
  have h := hG.adjMatrix_mulVec_dotProduct_adjMatrix_mulVec_le x
  rw [hx, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq] at h
  have hpos : 0 < x ⬝ᵥ x := by
    simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := x)).2 hx0
  rw [Real.le_sqrt G.largestEigenvalue_nonneg (Nat.cast_nonneg _)]
  exact le_of_mul_le_mul_right h hpos

end SimpleGraph
