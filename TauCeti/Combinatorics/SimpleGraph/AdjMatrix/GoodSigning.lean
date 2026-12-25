/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Signed
public import TauCeti.Combinatorics.SimpleGraph.Matching.Polynomial
import TauCeti.Analysis.Polynomial.Interlacing.SignVector
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.BipartiteSpectrum
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.ExpectedCharpoly
import TauCeti.Combinatorics.SimpleGraph.Matching.Charpoly
import TauCeti.Combinatorics.SimpleGraph.Matching.Roots
import TauCeti.LinearAlgebra.Matrix.Charpoly.Neg

/-!
# Signings below the matching polynomial

Marcus, Spielman and Srivastava prove that every finite simple graph `G` has a signing whose signed
adjacency matrix has every eigenvalue at most some root of the matching polynomial of `G`
(`SimpleGraph.exists_signedAdjMatrix_isRoot_le`). The expected characteristic polynomials of random
signings are real-rooted (`SimpleGraph.splits_sum_prod_charpoly_signedAdjMatrix`), so the
characteristic polynomials of the signings satisfy the sign vector criterion
`TauCeti.exists_isRoot_le_of_forall_splits_sum_prod`, and by Godsil and Gutman their sum is a
multiple of the matching polynomial (`SimpleGraph.sum_charpoly_signedAdjMatrix`).

By the Heilmann–Lieb bound, if all degrees are at most `d` with `d ≥ 2`, some signing has every
eigenvalue at most `2 √(d - 1)`. This bounds the eigenvalues from above only. For a bipartite graph
the spectrum of a signed adjacency matrix is symmetric about `0`, so the bound holds for absolute
values: this is why the resulting 2-lifts give bipartite Ramanujan graphs.

## Main results

* `SimpleGraph.exists_signedAdjMatrix_isRoot_le`: some signing has every eigenvalue at most some
  root of the matching polynomial.
* `SimpleGraph.exists_forall_isRoot_charpoly_signedAdjMatrix_le`: if all degrees are at most
  `d ≥ 2`, some signing has every eigenvalue at most `2 √(d - 1)`.
* `SimpleGraph.IsBipartite.isRoot_charpoly_signedAdjMatrix_neg_iff`: the spectrum of a signed
  adjacency matrix of a bipartite graph is symmetric about `0`.
* `SimpleGraph.IsBipartite.exists_forall_isRoot_charpoly_signedAdjMatrix_abs_le`: for a bipartite
  graph the bound `2 √(d - 1)` holds for the absolute values of the eigenvalues.

## References

* A. W. Marcus, D. A. Spielman, N. Srivastava, *Interlacing families I: bipartite Ramanujan
  graphs of all degrees*, Ann. of Math. 182 (2015), 307–325; arXiv:1304.4132v2, Theorems 5.2 and
  5.3 (p. 8) and the proof of Theorem 5.5 (p. 9).
-/

public section

open Matrix Polynomial

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **A signing below the matching polynomial** (Marcus–Spielman–Srivastava). Every finite simple
graph has a signing whose signed adjacency matrix has every eigenvalue at most some root of the
matching polynomial. -/
theorem exists_signedAdjMatrix_isRoot_le :
    ∃ s : G.edgeSet → ℤˣ, ∀ x : ℝ,
      ((G.signedAdjMatrix s).charpoly.map (Int.castRingHom ℝ)).IsRoot x →
        ∃ y : ℝ, (G.matchingPolynomial.map (Int.castRingHom ℝ)).IsRoot y ∧ x ≤ y := by
  obtain ⟨s, hs⟩ := TauCeti.exists_isRoot_le_of_forall_splits_sum_prod (n := Fintype.card V)
    (f := fun s : G.edgeSet → ℤˣ ↦ (G.signedAdjMatrix s).charpoly.map (Int.castRingHom ℝ))
    (fun s ↦ by rw [(charpoly_monic _).natDegree_map, charpoly_natDegree_eq_dim])
    (fun s ↦ by rw [((charpoly_monic _).map _).leadingCoeff]; exact one_pos)
    fun p hp ↦ splits_sum_prod_charpoly_signedAdjMatrix p hp
  refine ⟨s, fun x hx ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ := hs x hx
  refine ⟨y, ?_, hxy⟩
  rw [← Polynomial.map_sum, sum_charpoly_signedAdjMatrix, Polynomial.map_mul, map_C, IsRoot.def,
    eval_mul, eval_C, mul_eq_zero] at hy
  exact hy.resolve_left (by simp)

variable {G}

/-- If every degree is at most `d` and `d ≥ 2`, some signing has every eigenvalue of its signed
adjacency matrix at most `2 √(d - 1)`. -/
theorem exists_forall_isRoot_charpoly_signedAdjMatrix_le {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d) :
    ∃ s : G.edgeSet → ℤˣ, ∀ x : ℝ,
      ((G.signedAdjMatrix s).charpoly.map (Int.castRingHom ℝ)).IsRoot x →
        x ≤ 2 * √((d : ℝ) - 1) := by
  obtain ⟨s, hs⟩ := G.exists_signedAdjMatrix_isRoot_le
  refine ⟨s, fun x hx ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ := hs x hx
  exact hxy.trans ((Real.le_norm_self y).trans (G.norm_le_of_isRoot_matchingPolynomial hd hdeg hy))

/-- The spectrum of a signed adjacency matrix of a bipartite graph is symmetric about `0`. -/
theorem IsBipartite.isRoot_charpoly_signedAdjMatrix_neg_iff (hG : G.IsBipartite)
    (s : G.edgeSet → ℤˣ) {R : Type*} [CommRing R] {x : R} :
    ((G.signedAdjMatrix s).charpoly.map (Int.castRingHom R)).IsRoot (-x) ↔
      ((G.signedAdjMatrix s).charpoly.map (Int.castRingHom R)).IsRoot x := by
  have h := hG.charpoly_neg_of_forall_not_adj (M := (G.signedAdjMatrix s).map (Int.castRingHom R))
    fun v w hvw ↦ by simp [hvw]
  rw [← charpoly_map, IsRoot.def, IsRoot.def]
  nth_rw 2 [← h]
  rw [charpoly_neg, eval_mul, eval_comp]
  simp [((isUnit_neg_one (α := R)).pow _).mul_right_eq_zero]

/-- If a bipartite graph has every degree at most `d` and `d ≥ 2`, some signing has every eigenvalue
of its signed adjacency matrix in `[-2 √(d - 1), 2 √(d - 1)]`. -/
theorem IsBipartite.exists_forall_isRoot_charpoly_signedAdjMatrix_abs_le (hG : G.IsBipartite)
    {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d) :
    ∃ s : G.edgeSet → ℤˣ, ∀ x : ℝ,
      ((G.signedAdjMatrix s).charpoly.map (Int.castRingHom ℝ)).IsRoot x →
        |x| ≤ 2 * √((d : ℝ) - 1) := by
  obtain ⟨s, hs⟩ := exists_forall_isRoot_charpoly_signedAdjMatrix_le hd hdeg
  exact ⟨s, fun x hx ↦ abs_le'.2
    ⟨hs x hx, hs _ ((hG.isRoot_charpoly_signedAdjMatrix_neg_iff s).2 hx)⟩⟩

end SimpleGraph
