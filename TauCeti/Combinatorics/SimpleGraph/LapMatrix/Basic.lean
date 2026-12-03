/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic

/-!
# Basic identities for graph Laplacians

For a regular graph, the Laplacian is the degree times the identity minus adjacency
(`SimpleGraph.IsRegularOfDegree.lapMatrix_eq`), using Mathlib's `IsRegularOfDegree.degMatrix_eq`.
The Laplacian of an edge-disjoint union is the sum of the two Laplacians. In particular,
the Laplacians of a graph and its complement sum to the Laplacian of the complete graph.
For a regular graph, the kernel of the Laplacian is the adjacency eigenspace at the degree.
The trace of the Laplacian is twice the number of edges
(`SimpleGraph.trace_lapMatrix_eq_twice_card_edges`), which feeds the Laplacian eigenvalue sum.
Since the Laplacian is symmetric with `L 𝟙 = 0`, the all-ones vector is orthogonal to its range.
-/

public section

open Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- In a regular graph, the adjacency eigenspace at the degree is the Laplacian kernel. -/
theorem IsRegularOfDegree.eigenspace_adjMatrix_eq_ker_lapMatrix
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (h : G.IsRegularOfDegree k)
    (R : Type*) [CommRing R] :
    Module.End.eigenspace (G.adjMatrix R).mulVecLin (k : R) =
      (G.lapMatrix R).mulVecLin.ker := by
  ext x
  simp only [Module.End.mem_eigenspace_iff, LinearMap.mem_ker, mulVecLin_apply,
    lapMatrix, h.degMatrix_eq R, sub_mulVec, natCast_mulVec, sub_eq_zero, eq_comm]

/-- For a `d`-regular graph, the Laplacian is `d` times the identity minus adjacency. -/
theorem IsRegularOfDegree.lapMatrix_eq (R : Type*) [AddGroupWithOne R]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : G.IsRegularOfDegree d) :
    G.lapMatrix R = (d : Matrix V V R) - G.adjMatrix R := by
  rw [lapMatrix, hd.degMatrix_eq R]

/-- The trace of the Laplacian is twice the number of edges, by the graph degree-sum identity. -/
theorem trace_lapMatrix_eq_twice_card_edges (R : Type*) [NonAssocRing R]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.lapMatrix R).trace = 2 * (G.edgeFinset.card : R) := by
  rw [lapMatrix, trace_sub, trace_adjMatrix, sub_zero]
  rw [degMatrix, trace_diagonal, ← Nat.cast_sum]
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    congrArg (fun n : ℕ => (n : R)) G.sum_degrees_eq_twice_card_edges

/-- The Laplacians of a graph and its complement sum to the vertex count times the identity
minus the all-ones matrix. -/
theorem lapMatrix_add_lapMatrix_compl (R : Type*) [AddGroupWithOne R] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.lapMatrix R + Gᶜ.lapMatrix R = (Fintype.card V : Matrix V V R) - Matrix.of 1 := by
  have htop : (G ⊔ Gᶜ).lapMatrix R = (⊤ : SimpleGraph V).lapMatrix R := by
    congr 1
    exact sup_compl_eq_top
  rw [← lapMatrix_sup_of_disjoint R disjoint_compl_right, htop, lapMatrix_top]

/-- The all-ones vector is orthogonal to the range of the Laplacian: `𝟙 ⬝ᵥ (L *ᵥ y) = 0`. -/
theorem one_dotProduct_mulVec_lapMatrix (G : SimpleGraph V) [DecidableRel G.Adj] {R : Type*}
    [NonAssocRing R] (y : V → R) : 1 ⬝ᵥ (G.lapMatrix R *ᵥ y) = 0 := by
  -- Exchange the sums; each column of `L` sums to `0` since `L` is symmetric and `L 𝟙 = 0`.
  rw [one_dotProduct]
  simp only [mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun z _ ↦ ?_
  have h := congrFun (G.lapMatrix_mulVec_one_eq_zero (R := R)) z
  simp only [mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply] at h
  rw [← Finset.sum_mul, Finset.sum_congr rfl fun x _ ↦ (isSymm_lapMatrix R G).apply z x, h,
    zero_mul]

end SimpleGraph
