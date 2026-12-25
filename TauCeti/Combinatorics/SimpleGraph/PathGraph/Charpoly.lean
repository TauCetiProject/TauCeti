/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Charpoly
import TauCeti.Combinatorics.SimpleGraph.Charpoly.Sum
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic

/-!
# The characteristic polynomial of a path

The characteristic polynomial of the adjacency matrix of the path `Pₙ` on `n` vertices is the
rescaled Chebyshev polynomial `Sₙ` of the second kind, `Sₙ(X) = Uₙ(X / 2)`, characterised by
`S₀ = 1`, `S₁ = X` and `Sₙ₊₂ = X Sₙ₊₁ - Sₙ`. The recurrence is the pendant-vertex recursion
`p_G = X p_{G - v} - p_{G - u - v}` at the last vertex `v` of the path, whose deletion leaves
`Pₙ₊₁`, and whose deletion together with its neighbour `u` leaves `Pₙ`.

The identity holds over every commutative ring. Over `ℝ`, the roots of `Sₙ` are the eigenvalues
`2 cos (π j / (n + 1))`, `j = 1, …, n`, of the path; these polynomials are the building blocks of
the characteristic polynomials of graphs carrying pendant paths.

## Main results

* `SimpleGraph.charpoly_adjMatrix_pathGraph`: the characteristic polynomial of the adjacency
  matrix of `pathGraph n` is `Polynomial.Chebyshev.S R n`.

## References

* D. Cvetković, P. Rowlinson and S. Simić, *An Introduction to the Theory of Graph Spectra*,
  LMS Student Texts 75, Cambridge University Press (2010), §2.6, p. 47.
-/

public section

open Matrix Polynomial

namespace SimpleGraph

/-- The last vertex of the path on `n + 2` vertices has degree `1`. -/
private theorem degree_pathGraph_last (n : ℕ) :
    (pathGraph (n + 2)).degree (Fin.last (n + 1)) = 1 := by
  rw [degree_pathGraph]
  simp

/-- **The characteristic polynomial of a path.** Over any commutative ring, the characteristic
polynomial of the adjacency matrix of the path on `n` vertices is the rescaled Chebyshev
polynomial `Sₙ`, with `S₀ = 1`, `S₁ = X` and `Sₙ₊₂ = X Sₙ₊₁ - Sₙ`. -/
theorem charpoly_adjMatrix_pathGraph (R : Type*) [CommRing R] (n : ℕ) :
    ((pathGraph n).adjMatrix R).charpoly = Chebyshev.S R n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [charpoly_isEmpty]
  | one =>
    have h : (pathGraph 1).adjMatrix R = 0 := by
      ext i j
      simp [adjMatrix_apply, Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
    simp [h, charpoly_zero]
  | more n ih₀ ih₁ =>
    have hadj : (pathGraph (n + 2)).Adj ⟨n, by omega⟩ (Fin.last (n + 1)) := by
      simp [pathGraph_adj]
    rw [charpoly_adjMatrix_of_leaf _ R hadj (degree_pathGraph_last n),
      (Embedding.pathGraph (n + 1) (n + 2) (by omega)).charpoly_adjMatrix_induce_of_range_eq R,
      (Embedding.pathGraph n (n + 2) (by omega)).charpoly_adjMatrix_induce_of_range_eq R, ih₀,
      ih₁]
    · push_cast
      rw [Chebyshev.S_add_two]
    all_goals
      ext i
      have := i.isLt
      simp [Fin.range_castLE, Fin.ext_iff]
      omega

end SimpleGraph
