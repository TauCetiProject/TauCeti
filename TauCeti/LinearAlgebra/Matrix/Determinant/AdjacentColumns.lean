/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Determinants of sums of adjacent column windows

Let `X` be a matrix with `l` rows and `l + 1` columns over a commutative ring, and `t` a scalar.
Its last `l` columns and its first `l` columns are two square matrices, and the square matrix

`(X i (j + 1) + t X i j)_(i, j < l)`

combines each column with `t` times its left neighbour. Expanding by multilinearity in the
columns, every term that does not repeat a column picks the left column for the first `c` indices
and the right column for the others, so

`det (X i (j + 1) + t X i j) = ∑_(c ≤ l) tᶜ det (X with column c deleted)`

(`Matrix.det_submatrix_succ_add_smul_submatrix_castSucc`). Coefficientwise in `t`, the minor of
`X` without column `c` is the sum of the determinants that take `c` columns from the left window
and the remaining columns from the right one.

The proof borders `X` by the row `((-t)ᶜ)_c`. Expanding along that row gives the right-hand side;
adding `t` times each column to the next one, a unitriangular column operation, clears the row
except for its first entry and leaves the left-hand side.

This expansion is what the operator `g ↦ ∑ᶜ tᶜ e_c^⊥ g` on symmetric functions does to a
Jacobi--Trudi determinant: it replaces each `h_k` by `h_k + t h_(k-1)`.
-/

public section

namespace Matrix

variable {R : Type*} [CommRing R]

/-- **The determinant of adjacent column windows combined with a scalar.** For a matrix `X` with
`l` rows and `l + 1` columns and a scalar `t`, the determinant of the square matrix
`(X i (j + 1) + t X i j)_(i, j)` is `∑_c tᶜ` times the minor of `X` without column `c`. -/
theorem det_submatrix_succ_add_smul_submatrix_castSucc {l : ℕ}
    (X : Matrix (Fin l) (Fin (l + 1)) R) (t : R) :
    (X.submatrix id Fin.succ + t • X.submatrix id Fin.castSucc).det =
      ∑ c : Fin (l + 1), t ^ (c : ℕ) * (X.submatrix id c.succAbove).det := by
  -- Border `X` by the row `((-t)ᶜ)_c`.
  set Y : Matrix (Fin (l + 1)) (Fin (l + 1)) R := of (vecCons (fun c => (-t) ^ (c : ℕ)) X)
  -- The superdiagonal shift: `Y * N` moves each column of `Y` one place to the right.
  set N : Matrix (Fin (l + 1)) (Fin (l + 1)) R := of fun a b => if (a : ℕ) + 1 = b then 1 else 0
    with hNdef
  have hY0 (c : Fin (l + 1)) : Y 0 c = (-t) ^ (c : ℕ) := by simp [Y]
  -- Below its first row, `Y` is `X` by construction (`Matrix.vecCons` at a successor index).
  have hYsucc (i : Fin l) (c : Fin (l + 1)) : Y i.succ c = X i c := rfl
  have hN0 (a : Fin (l + 1)) : (Y * N) a 0 = 0 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ => by simp [hNdef]
  have hNsucc (a : Fin (l + 1)) (b : Fin l) : (Y * N) a b.succ = Y a b.castSucc := by
    rw [Matrix.mul_apply, Finset.sum_eq_single b.castSucc]
    · simp [hNdef]
    · intro k _ hk
      have : (k : ℕ) ≠ b := fun h => hk (Fin.ext h)
      simp [hNdef, this]
    · simp
  -- `1 + t • N` is unitriangular.
  have hU : (1 + t • N).det = 1 := by
    rw [det_of_isUpperTriangular]
    · simp [hNdef]
    · intro a b hba
      have h1 : (a : ℕ) + 1 ≠ b := by have : (b : ℕ) < a := hba; omega
      have h2 : a ≠ b := (ne_of_lt hba).symm
      simp [hNdef, h1, Matrix.one_apply_ne h2]
  -- Expanding `Y` along its first row gives the right-hand side.
  have hY : Y.det = ∑ c : Fin (l + 1), t ^ (c : ℕ) * (X.submatrix id c.succAbove).det := by
    rw [det_succ_row_zero]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hYsub : Y.submatrix Fin.succ c.succAbove = X.submatrix id c.succAbove := by
      ext i j
      exact hYsucc i _
    rw [hY0, ← mul_pow, neg_one_mul, neg_neg, hYsub]
  -- After the column operation the first row of `Y * (1 + t • N)` is `(1, 0, …, 0)`.
  rw [← hY, ← mul_one Y.det, ← hU, ← det_mul, det_succ_row_zero, Fin.sum_univ_succ,
    Finset.sum_eq_zero fun j _ => ?_, add_zero]
  · simp only [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.add_apply,
      Matrix.smul_apply, hN0, hY0, smul_zero, add_zero, Fin.val_zero, pow_zero, one_mul,
      Fin.succAbove_zero]
    congr 1
    ext i j
    simp [hNsucc, hYsucc]
  · simp only [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.add_apply,
      Matrix.smul_apply, hNsucc, hY0, smul_eq_mul, Fin.val_succ, Fin.val_castSucc]
    ring

end Matrix
