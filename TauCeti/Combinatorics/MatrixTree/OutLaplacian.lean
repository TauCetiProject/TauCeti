/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# The out-degree Laplacian of directed weights

For a matrix `w` of directed weights, `Matrix.outLaplacian w` is the diagonal matrix of row
sums minus `w`. Its rows sum to zero, and its diagonal depends only on off-diagonal weights:
loops cancel. This convention pairs principal minors with trees whose arrows point towards
the deleted vertex.

The file gives the entry and matrix-vector formulas, invariance under changing loop weights,
and the specializations to stochastic matrices, matrices with zero row sums, and simple graphs.
The determinant vanishes on a nonempty vertex type; on the empty type it is instead one.

The directed Laplacian convention follows R. P. Stanley, *Topics in Algebraic Combinatorics*,
draft of 1 February 2013, Theorem 10.4, p. 193.
-/

public section

open Finset

namespace Matrix

variable {V R : Type*} [Fintype V] [DecidableEq V]

section AddCommGroup

variable [AddCommGroup R]

/-- The out-degree Laplacian: diagonal row sums minus the matrix of directed weights.
An entry `w i j` is the weight of an arrow from `i` to `j`. -/
def outLaplacian (w : Matrix V V R) : Matrix V V R :=
  diagonal (fun i => ∑ j, w i j) - w

/-- The defining matrix formula for the out-degree Laplacian. -/
theorem outLaplacian_def (w : Matrix V V R) :
    w.outLaplacian = diagonal (fun i => ∑ j, w i j) - w := (rfl)

/-- The Laplacian of zero weights is zero. -/
@[simp] theorem outLaplacian_zero : (0 : Matrix V V R).outLaplacian = 0 := by
  simp [outLaplacian]

/-- Entrywise formula for the out-degree Laplacian. -/
theorem outLaplacian_apply (w : Matrix V V R) (i j : V) :
    w.outLaplacian i j = (if i = j then ∑ k, w i k else 0) - w i j := by
  simp [outLaplacian, diagonal_apply]

/-- The diagonal entry is the sum of all outgoing weights except loops. -/
@[simp] theorem outLaplacian_apply_diag (w : Matrix V V R) (i : V) :
    w.outLaplacian i i = ∑ j ∈ univ.erase i, w i j := by
  simp [outLaplacian_apply, sum_erase_eq_sub]

/-- Off the diagonal the Laplacian is the negative of the weight. -/
@[simp] theorem outLaplacian_apply_ne (w : Matrix V V R) {i j : V} (h : i ≠ j) :
    w.outLaplacian i j = -w i j := by
  simp [outLaplacian_apply, h]

/-- Changing loop weights leaves the out-degree Laplacian unchanged. -/
theorem outLaplacian_congr {w w' : Matrix V V R}
    (h : ∀ i j, i ≠ j → w i j = w' i j) : w.outLaplacian = w'.outLaplacian := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [outLaplacian_apply_diag]
    exact sum_congr rfl fun k hk => h i k (ne_of_mem_erase hk).symm
  · simp [outLaplacian_apply_ne, hij, h i j hij]

/-- Equality of out-degree Laplacians is exactly equality of off-diagonal weights. -/
theorem outLaplacian_eq_iff (w w' : Matrix V V R) :
    w.outLaplacian = w'.outLaplacian ↔ ∀ i j, i ≠ j → w i j = w' i j := by
  refine ⟨fun h i j hij => ?_, outLaplacian_congr⟩
  simpa only [outLaplacian_apply_ne _ hij, neg_inj] using congrFun (congrFun h i) j

/-- Every row of the out-degree Laplacian sums to zero. -/
@[simp] theorem sum_outLaplacian_row (w : Matrix V V R) (i : V) :
    ∑ j, w.outLaplacian i j = 0 := by
  simp [outLaplacian, diagonal_apply, sum_sub_distrib]

/-- The Laplacian of weights with zero row sums is their negative. -/
theorem outLaplacian_eq_neg_of_sum_eq_zero (w : Matrix V V R)
    (h : ∀ i, ∑ j, w i j = 0) : w.outLaplacian = -w := by
  simp [outLaplacian, h]

end AddCommGroup

/-- The Laplacian acts by the weighted sum of differences from the current vertex. -/
theorem outLaplacian_mulVec_apply [NonUnitalNonAssocRing R]
    (w : Matrix V V R) (x : V → R) (i : V) :
    (w.outLaplacian *ᵥ x) i = ∑ j, w i j * (x i - x j) := by
  rw [outLaplacian_def, sub_mulVec, Pi.sub_apply, mulVec_diagonal]
  simp [mulVec, dotProduct, mul_sub, sum_sub_distrib, sum_mul]

/-- The constant vector of ones lies in the kernel of the out-degree Laplacian. -/
@[simp] theorem outLaplacian_mulVec_one [NonAssocRing R] (w : Matrix V V R) :
    w.outLaplacian *ᵥ 1 = 0 := by
  ext i
  simp [outLaplacian_mulVec_apply]

/-- If all row sums are one, the Laplacian is the identity minus the weight matrix. -/
theorem outLaplacian_eq_one_sub_of_sum_eq_one [AddCommGroupWithOne R] (w : Matrix V V R)
    (h : ∀ i, ∑ j, w i j = 1) : w.outLaplacian = 1 - w := by
  simp [outLaplacian, h]

/-- On a nonempty vertex type the out-degree Laplacian has zero determinant. -/
@[simp] theorem det_outLaplacian [CommRing R] [Nonempty V] (w : Matrix V V R) :
    w.outLaplacian.det = 0 := by
  obtain ⟨i⟩ := ‹Nonempty V›
  apply det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors (i := i)
    (outLaplacian_mulVec_one w)
  simp

/-- The out-degree Laplacian of a stochastic matrix is `1 - P`. -/
theorem outLaplacian_eq_one_sub_of_mem_rowStochastic [Ring R] [PartialOrder R]
    [IsOrderedRing R] (P : Matrix V V R) (hP : P ∈ rowStochastic R V) :
    P.outLaplacian = 1 - P :=
  outLaplacian_eq_one_sub_of_sum_eq_one P (sum_row_of_mem_rowStochastic hP)

end Matrix

namespace SimpleGraph

variable {V R : Type*} [Fintype V] [DecidableEq V] [AddCommGroupWithOne R]

/-- On a simple graph's adjacency matrix, the directed definition recovers its Laplacian. -/
@[simp] theorem outLaplacian_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix R).outLaplacian = G.lapMatrix R := by
  simp only [Matrix.outLaplacian, lapMatrix, degMatrix, degree_eq_sum_if_adj, adjMatrix_apply]

end SimpleGraph
