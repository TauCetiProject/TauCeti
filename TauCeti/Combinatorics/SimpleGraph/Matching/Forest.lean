/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Matching.Charpoly

/-!
# The matching polynomial of a forest

For a finite forest, the characteristic polynomial of the adjacency matrix equals its
matching polynomial. Consequently identities about the matching polynomial of a tree can
be studied using its adjacency eigenvalues. No connectedness or nonemptiness is required.

Every signing of a forest has the same characteristic polynomial, so the Godsil–Gutman
average is already the unsigned characteristic polynomial.

## References

* C. D. Godsil, *Algebraic matching theory*, Electron. J. Combin. 2 (1995), #R8, §1.
* D. A. Spielman, *Spectral Graph Theory*, Lecture 26 (2018), Theorem 26.3.2.
-/

public section

open Polynomial

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The adjacency characteristic polynomial of a finite forest is its matching polynomial. -/
theorem IsAcyclic.charpoly_adjMatrix_eq_matchingPolynomial (hG : G.IsAcyclic) :
    (G.adjMatrix ℤ).charpoly = G.matchingPolynomial := by
  have h := G.sum_charpoly_signedAdjMatrix
  simp_rw [hG.charpoly_signedAdjMatrix] at h
  have hn : (Polynomial.C ((2 : ℤ) ^ Fintype.card G.edgeSet) : ℤ[X]) ≠ 0 := by
    simp
  apply mul_left_cancel₀ hn
  simpa [Polynomial.smul_eq_C_mul] using h

end SimpleGraph
