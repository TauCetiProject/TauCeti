/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The adjacency matrix of a box product

The adjacency matrix of the box (Cartesian) product `G □ H` is the Kronecker sum
`A(G) ⊗ I + I ⊗ A(H)`, and its two summands commute.

## Main results

* `SimpleGraph.adjMatrix_boxProd`: `A(G □ H) = A(G) ⊗ I + I ⊗ A(H)`.
* `SimpleGraph.commute_adjMatrix_kronecker_one_one_kronecker_adjMatrix`: the summands
  `A(G) ⊗ I` and `I ⊗ A(H)` commute.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, §1.4.6, p. 10.
-/

public section

open Matrix
open scoped Kronecker

namespace SimpleGraph

variable {V W : Type*} [DecidableEq V] [DecidableEq W]
  {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- The adjacency matrix of the box product `G □ H` is the Kronecker sum
`A(G) ⊗ I + I ⊗ A(H)`. -/
theorem adjMatrix_boxProd [DecidableRel (G □ H).Adj] (R : Type*) [NonAssocSemiring R] :
    (G □ H).adjMatrix R =
      G.adjMatrix R ⊗ₖ (1 : Matrix W W R) + (1 : Matrix V V R) ⊗ₖ H.adjMatrix R := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [adjMatrix_apply, boxProd_adj]
  by_cases hac : a = c <;> by_cases hbd : b = d <;> simp [hac, hbd]

/-- The two summands `A(G) ⊗ I` and `I ⊗ A(H)` of the adjacency matrix of `G □ H` commute. -/
theorem commute_adjMatrix_kronecker_one_one_kronecker_adjMatrix [Fintype V] [Fintype W]
    (R : Type*) [CommSemiring R] :
    Commute (G.adjMatrix R ⊗ₖ (1 : Matrix W W R)) ((1 : Matrix V V R) ⊗ₖ H.adjMatrix R) := by
  simp only [Commute, SemiconjBy, ← mul_kronecker_mul, mul_one, one_mul]

end SimpleGraph
