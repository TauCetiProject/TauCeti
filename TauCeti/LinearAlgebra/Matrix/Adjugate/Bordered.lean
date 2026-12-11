/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.LinearCombination

/-!
# Determinants of bordered matrices

A square matrix indexed by `Fin (k + 1)` is a `k × k` block `A`, bordered by a last column `b`,
a last row `c` and a corner entry `d`. Its determinant is `d * det A - c ⬝ᵥ adj A *ᵥ b`, with no
invertibility assumption on `A` or `d`.

## Main results

* `Matrix.det_succ_eq_mul_det_sub_dotProduct_adjugate_mulVec`: the bordered determinant formula.
-/

public section

open Fin

namespace Matrix

variable {R : Type*} [CommRing R]

private theorem neg_one_pow_add_succ_mul_neg_one_pow (a b k : ℕ) :
    (-1 : R) ^ (a + (k + 1)) * (-1) ^ (k + b) = -(-1) ^ (b + a) := by
  rw [← pow_add, show a + (k + 1) + (k + b) = b + a + 1 + 2 * k by ring, pow_add, pow_add,
    pow_mul]
  simp

/-- **The bordered determinant formula.** A matrix indexed by `Fin (k + 1)` has determinant
`d * det A - c ⬝ᵥ adj A *ᵥ b`, where `A` is its leading `k × k` block, `b` and `c` are the rest of
its last column and last row, and `d` is its corner entry. -/
theorem det_succ_eq_mul_det_sub_dotProduct_adjugate_mulVec {k : ℕ}
    (M : Matrix (Fin (k + 1)) (Fin (k + 1)) R) :
    M.det = M (last k) (last k) * (M.submatrix castSucc castSucc).det -
      (fun j ↦ M (last k) (castSucc j)) ⬝ᵥ
        ((M.submatrix castSucc castSucc).adjugate *ᵥ fun i ↦ M (castSucc i) (last k)) := by
  rcases k with _ | k
  · simp [det_unique, dotProduct]
  rw [det_succ_column M (last (k + 1)), Fin.sum_univ_castSucc]
  simp only [succAbove_last, val_last, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul,
    val_castSucc]
  rw [add_comm, sub_eq_add_neg, mul_comm (M (last (k + 1)) (last (k + 1)))]
  congr 1
  simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [det_succ_row _ (last k), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [adjugate_fin_succ_eq_det_submatrix]
  simp only [submatrix_apply, succAbove_last, val_last]
  have hsub : (M.submatrix (castSucc i).succAbove castSucc).submatrix castSucc j.succAbove =
      (M.submatrix castSucc castSucc).submatrix i.succAbove j.succAbove := by
    ext r s
    simp only [submatrix_apply, succAbove, Fin.lt_def, val_castSucc]
    split_ifs <;> rfl
  have hl : (castSucc i).succAbove (last k) = last (k + 1) := by
    rw [succAbove_of_le_castSucc _ _ (castSucc_le_castSucc_iff.2 (le_last i)), succ_last]
  rw [hsub, hl]
  linear_combination (M (castSucc i) (last (k + 1)) * M (last (k + 1)) (castSucc j) *
    ((M.submatrix castSucc castSucc).submatrix i.succAbove j.succAbove).det) *
    neg_one_pow_add_succ_mul_neg_one_pow (R := R) (i : ℕ) (j : ℕ) k

end Matrix
