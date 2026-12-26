/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import TauCeti.Combinatorics.SimpleGraph.DistanceRegular.Basic

/-!
# Distance matrices and the distance recurrence

The *distance matrix* `A_i` of a graph is the `0`–`1` matrix of distance `i`: its entry at
`(x, y)` is `1` when `dist x y = i` and `0` otherwise. On a connected graph `A_0 = I`, `A_1` is the
adjacency matrix `A`, `A_i = 0` beyond the diameter `d`, and `A_0 + ⋯ + A_d = J`, the all-ones
matrix.

On a distance-regular graph with intersection numbers `b_i`, `a_i`, `c_i` the distance matrices
satisfy the *three-term recurrence*

  `A A_(i+1) = b_i A_i + a_(i+1) A_(i+1) + c_(i+2) A_(i+2)`,

so by induction each `A_i` is a polynomial of degree `i` in `A`. The recurrence is what ties the
spectrum of a distance-regular graph to the tridiagonal intersection matrix with subdiagonal
`c_i`, diagonal `a_i` and superdiagonal `b_i`.

## Main definitions

* `SimpleGraph.distAdjMatrix`: the distance matrix `A_i`.

## Main results

* `SimpleGraph.Preconnected.distAdjMatrix_zero`, `SimpleGraph.distAdjMatrix_one`: `A_0 = I` on a
  preconnected graph and `A_1 = A`.
* `SimpleGraph.distAdjMatrix_eq_zero`: `A_i = 0` for `i > diam` on a graph of finite diameter.
* `SimpleGraph.sum_distAdjMatrix`: `A_0 + ⋯ + A_d = J` on a graph of finite diameter `d`.
* `SimpleGraph.trace_distAdjMatrix`: `A_0` has trace `|V|` and `A_i` has trace `0` for `i ≠ 0`.
* `SimpleGraph.adjMatrix_mul_distAdjMatrix_apply_eq_card`: the entry of `A A_j` at `(x, y)` counts
  the neighbours of `x` at distance `j` from `y`.
* `SimpleGraph.IsDistanceRegular.adjMatrix_mul_distAdjMatrix_apply`: on a distance-regular graph
  the entry of `A A_j` at `(x, y)` is the intersection number `intersectionCount (dist x y) j`.
* `SimpleGraph.IsDistanceRegular.adjMatrix_mul_distAdjMatrix`: **the distance recurrence**.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012, §12.1,
  p. 177.
* A. E. Brouwer and H. Van Maldeghem, *Strongly Regular Graphs*, Cambridge University Press,
  2022, §1.2, p. 18.
-/

public section

open Finset Matrix

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V) (R : Type*)

/-- The **distance matrix** `A_i` of a graph: the `0`–`1` matrix whose entry at `(x, y)` is `1`
exactly when `dist x y = i`. Since `SimpleGraph.dist` is `0` between vertices in different
components, `A_0` also marks those pairs; on a preconnected graph `A_0 = 1`
(`SimpleGraph.Preconnected.distAdjMatrix_zero`). -/
noncomputable def distAdjMatrix [Zero R] [One R] (i : ℕ) : Matrix V V R :=
  Matrix.of fun x y ↦ if G.dist x y = i then 1 else 0

variable {G R}

@[simp]
theorem distAdjMatrix_apply [Zero R] [One R] (i : ℕ) (x y : V) :
    G.distAdjMatrix R i x y = if G.dist x y = i then 1 else 0 := (rfl)

@[simp]
theorem transpose_distAdjMatrix [Zero R] [One R] (i : ℕ) :
    (G.distAdjMatrix R i)ᵀ = G.distAdjMatrix R i := by
  ext x y
  simp [dist_comm]

theorem isSymm_distAdjMatrix [Zero R] [One R] (i : ℕ) : (G.distAdjMatrix R i).IsSymm :=
  transpose_distAdjMatrix i

/-- On a preconnected graph the distance-`0` matrix is the identity. -/
theorem Preconnected.distAdjMatrix_zero [DecidableEq V] [Zero R] [One R] (hG : G.Preconnected) :
    G.distAdjMatrix R 0 = 1 := by
  ext x y
  simp [Matrix.one_apply, (hG x y).dist_eq_zero_iff]

/-- The distance-`1` matrix is the adjacency matrix. -/
@[simp]
theorem distAdjMatrix_one [DecidableRel G.Adj] [Zero R] [One R] :
    G.distAdjMatrix R 1 = G.adjMatrix R := by
  ext x y
  simp [adjMatrix_apply, dist_eq_one_iff_adj]

/-- On a graph of finite extended diameter no pair of vertices is farther apart than the
diameter, so the distance matrices vanish beyond it. -/
theorem distAdjMatrix_eq_zero [Zero R] [One R] (hG : G.ediam ≠ ⊤) {i : ℕ} (hi : G.diam < i) :
    G.distAdjMatrix R i = 0 := by
  ext x y
  have := dist_le_diam hG (u := x) (v := y)
  simp [show G.dist x y ≠ i by omega]

/-- On a graph of finite extended diameter `d` the distance matrices `A_0, …, A_d` sum to the
all-ones matrix: each pair of vertices is at exactly one distance at most `d`. -/
theorem sum_distAdjMatrix [AddCommMonoidWithOne R] (hG : G.ediam ≠ ⊤) :
    ∑ i ∈ range (G.diam + 1), G.distAdjMatrix R i = Matrix.of fun _ _ ↦ 1 := by
  ext x y
  simp [Matrix.sum_apply, Nat.lt_succ_iff.2 (dist_le_diam hG)]

/-- The trace of the distance-`i` matrix is the number of vertices for `i = 0` and `0`
otherwise, since every vertex is at distance `0` from itself. -/
@[simp] theorem trace_distAdjMatrix [Fintype V] [AddCommMonoidWithOne R] (i : ℕ) :
    (G.distAdjMatrix R i).trace = if i = 0 then (Fintype.card V : R) else 0 := by
  split_ifs with h
  · simp [Matrix.trace, h]
  · simp [Matrix.trace, Ne.symm h]

/-- The entry of `A A_j` at `(x, y)` is the number of neighbours of `x` at distance `j` from `y`. -/
theorem adjMatrix_mul_distAdjMatrix_apply_eq_card [Fintype V] [DecidableRel G.Adj]
    [NonAssocSemiring R] (j : ℕ) (x y : V) :
    (G.adjMatrix R * G.distAdjMatrix R j) x y = #{z | G.Adj x z ∧ G.dist y z = j} := by
  rw [adjMatrix_mul_apply]
  simp [sum_boole, neighborFinset_eq_filter, filter_filter, dist_comm]

namespace IsDistanceRegular

variable [Fintype V] [DecidableRel G.Adj] (hG : G.IsDistanceRegular)
include hG

/-- On a distance-regular graph the entry of `A A_j` at `(x, y)`, the number of neighbours of `x`
at distance `j` from `y`, is the intersection number `intersectionCount (dist x y) j`. -/
theorem adjMatrix_mul_distAdjMatrix_apply [NonAssocSemiring R] (j : ℕ) (x y : V) :
    (G.adjMatrix R * G.distAdjMatrix R j) x y = G.intersectionCount (G.dist x y) j := by
  rw [adjMatrix_mul_distAdjMatrix_apply_eq_card, hG.card_adj_dist_eq_intersectionCount, dist_comm]

/-- **The distance recurrence.** On a distance-regular graph with intersection numbers `b_i`,
`a_i`, `c_i`, the distance matrices satisfy
`A A_(i+1) = b_i A_i + a_(i+1) A_(i+1) + c_(i+2) A_(i+2)` for every `i`. -/
theorem adjMatrix_mul_distAdjMatrix [NonAssocSemiring R] (i : ℕ) :
    G.adjMatrix R * G.distAdjMatrix R (i + 1) =
      (G.intersectionB i : R) • G.distAdjMatrix R i +
        (G.intersectionA (i + 1) : R) • G.distAdjMatrix R (i + 1) +
        (G.intersectionC (i + 2) : R) • G.distAdjMatrix R (i + 2) := by
  ext x y
  rw [hG.adjMatrix_mul_distAdjMatrix_apply]
  simp only [Matrix.add_apply, Matrix.smul_apply, distAdjMatrix_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  -- The entry of `A A_(i+1)` at a pair at distance `h` is `intersectionCount h (i + 1)`, which is
  -- `b_i`, `a_(i+1)` or `c_(i+2)` for `h = i`, `i + 1`, `i + 2`, and `0` otherwise.
  obtain h | h | h | h :=
    (by omega : G.dist x y = i ∨ G.dist x y = i + 1 ∨ G.dist x y = i + 2 ∨
      (i + 2 < G.dist x y ∨ G.dist x y + 1 < i + 1))
  · simp [h, intersectionB_def]
  · simp [h, intersectionA_def]
  · simp [h, intersectionC_def]
  · have h0 : ¬G.dist x y = i ∧ ¬G.dist x y = i + 1 ∧ ¬G.dist x y = i + 2 := by omega
    have hz : G.intersectionCount (G.dist x y) (i + 1) = 0 :=
      intersectionCount_eq_zero (by omega)
    simp [h0, hz]

end IsDistanceRegular

end SimpleGraph
