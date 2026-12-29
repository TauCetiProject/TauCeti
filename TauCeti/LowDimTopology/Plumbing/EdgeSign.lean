/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Plumbing.IntersectionForm
public import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic

/-!
# Changing the edge signs of a plumbing form

The intersection matrix of a plumbing graph is the framing diagonal plus the adjacency matrix.
If integer units `ε` take opposite values on adjacent vertices, then conjugating by the diagonal
matrix of `ε` keeps the framing diagonal and negates every edge entry. The result is the matrix
with the same diagonal and all edge entries `-1`; it is integrally congruent to the plumbing form,
and is not its negative.

## Main results

* `TauCeti.PlumbingGraph.diagonal_mul_intersectionMatrix_mul_diagonal`: conjugation by a
  diagonal matrix of integer units with opposite values on adjacent vertices gives the framing
  diagonal minus the adjacency matrix.
-/

public section

namespace TauCeti

namespace PlumbingGraph

open Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] (P : PlumbingGraph V)

/-- Conjugating the intersection matrix by a diagonal matrix of integer units with opposite
values on adjacent vertices keeps the framing diagonal and changes the sign of every edge. -/
theorem diagonal_mul_intersectionMatrix_mul_diagonal {ε : V → ℤˣ}
    (hε : ∀ ⦃v w⦄, P.toSimpleGraph.Adj v w → ε v = -ε w) :
    diagonal (fun v ↦ (ε v : ℤ)) * P.intersectionMatrix * diagonal (fun v ↦ (ε v : ℤ)) =
      diagonal P.weight - P.toSimpleGraph.adjMatrix ℤ := by
  set D : Matrix V V ℤ := diagonal fun v ↦ (ε v : ℤ)
  have hM : P.intersectionMatrix = diagonal P.weight + P.toSimpleGraph.adjMatrix ℤ := by
    ext i j
    rw [intersectionMatrix_apply, Matrix.add_apply, diagonal_apply, SimpleGraph.adjMatrix_apply]
  have hD : D * D = 1 := diagonal_intCast_units_mul_self ε
  have hanti : D * P.toSimpleGraph.adjMatrix ℤ = -(P.toSimpleGraph.adjMatrix ℤ * D) :=
    P.toSimpleGraph.diagonal_mul_eq_neg_mul_diagonal_of_forall_not_adj
      (fun _ _ h ↦ by rw [hε h, Units.val_neg])
      (fun _ _ h ↦ by rw [SimpleGraph.adjMatrix_apply, ite_eq_right h])
      (fun _ _ ↦ Commute.all _ _)
  have hadj : D * P.toSimpleGraph.adjMatrix ℤ * D = -P.toSimpleGraph.adjMatrix ℤ := by
    rw [hanti, Matrix.neg_mul, mul_assoc, hD, mul_one]
  have hdiag : D * diagonal P.weight * D = diagonal P.weight := by
    have hc : Commute D (diagonal P.weight) := commute_diagonal _ _
    rw [hc.eq, mul_assoc, hD, mul_one]
  rw [hM, mul_add, add_mul, hdiag, hadj, sub_eq_add_neg]

end PlumbingGraph

end TauCeti
