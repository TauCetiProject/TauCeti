/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-
The adapted portions retain the following notice from solved-conjectures:

MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import TauCeti.LinearAlgebra.Matrix.Determinant.TotallyNonneg.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic

/-!
# A minor test for lower triangular matrices

A lower triangular matrix is totally nonnegative if its minors on consecutive rows and initial
columns are positive. Normalizing its first column and taking adjacent row differences gives
the smaller matrix in Neville elimination.

The elimination argument is adapted from `isTotallyNonneg_of_lowerTriangular_flag_pos` in
`lean/Conjectures/WangYangFussNarayanaCriteria.lean` of
https://github.com/1337isnot1337/solved-conjectures, commit `f4dc8be` (MIT).
-/

public section

namespace Matrix

/-- A matrix with first column one and all other entries of its first row zero factors as
the lower matrix of ones times the block extension of its adjacent row differences. -/
theorem eq_lowerOnes_mul_cornerBlockSucc {R : Type*} [Ring R] {n : ℕ}
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hcol : ∀ i, L i 0 = 1)
    (hrow : ∀ j : Fin n, L 0 j.succ = 0) :
    L = (of fun i j : Fin (n + 1) ↦ if j ≤ i then 1 else 0) *
      cornerBlockSucc 1 (of fun i j : Fin n ↦ L i.succ j.succ - L i.castSucc j.succ) := by
  ext i j
  induction j using Fin.cases with
  | zero => simp [Matrix.mul_apply, Fin.sum_univ_succ, hcol]
  | succ j =>
    induction i using Fin.cases with
    | zero => simp [Matrix.mul_apply, hrow]
    | succ i =>
      simp only [Matrix.mul_apply, Fin.sum_univ_succ, cornerBlockSucc_zero_succ,
        cornerBlockSucc_succ_succ, of_apply, Fin.succ_le_succ_iff,
        ite_mul, one_mul, zero_mul]
      have ht := Fin.sum_Iic_sub i (fun r ↦ L r j.succ)
      simpa [Finset.sum_ite, Finset.filter_ge_eq_Iic, hrow] using ht.symm

private theorem initialColumnMinors_pos_rowNormalize {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (hcol : ∀ i, 0 < L i 0)
    (hflag : ∀ (k start : ℕ) (h : start + k ≤ n + 1),
      0 < (of fun i j : Fin k ↦ L ⟨start + i.val, by omega⟩ ⟨j.val, by omega⟩).det) :
    ∀ (k start : ℕ) (h : start + k ≤ n + 1),
      0 < (of fun i j : Fin k ↦
        L ⟨start + i.val, by omega⟩ ⟨j.val, by omega⟩ /
          L ⟨start + i.val, by omega⟩ 0).det := by
  intro k start h
  have heq : (of fun i j : Fin k ↦
      L ⟨start + i.val, by omega⟩ ⟨j.val, by omega⟩ / L ⟨start + i.val, by omega⟩ 0) =
      diagonal (fun i : Fin k ↦ (L ⟨start + i.val, by omega⟩ 0)⁻¹) *
        of (fun i j : Fin k ↦ L ⟨start + i.val, by omega⟩ ⟨j.val, by omega⟩) := by
    ext i j
    simp [diagonal_mul, div_eq_mul_inv, mul_comm]
  rw [heq, det_mul, det_diagonal]
  exact mul_pos (Finset.prod_pos fun i _ ↦ inv_pos.mpr (hcol _)) (hflag k start h)

private theorem initialColumnMinors_pos_rowDiff {K : Type*} [CommRing K] [PartialOrder K]
    {n : ℕ}
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (hcol : ∀ i, L i 0 = 1)
    (hflag : ∀ (k start : ℕ) (h : start + k ≤ n + 1),
      0 < (of fun i j : Fin k ↦ L ⟨start + i.val, by omega⟩ ⟨j.val, by omega⟩).det) :
    ∀ (k start : ℕ) (h : start + k ≤ n),
      0 < (of fun i j : Fin k ↦
        L (⟨start + i.val, by omega⟩ : Fin n).succ
            (⟨j.val, by omega⟩ : Fin n).succ -
          L (⟨start + i.val, by omega⟩ : Fin n).castSucc
            (⟨j.val, by omega⟩ : Fin n).succ).det := by
  intro k start h
  let A := of fun i j : Fin (k + 1) ↦
    L ⟨start + i.val, by omega⟩ ⟨j.val, by omega⟩
  have hA : ∀ i, A i 0 = 1 := fun i ↦ hcol _
  have heq : (of fun i j : Fin k ↦
      L (⟨start + i.val, by omega⟩ : Fin n).succ (⟨j.val, by omega⟩ : Fin n).succ -
        L (⟨start + i.val, by omega⟩ : Fin n).castSucc
          (⟨j.val, by omega⟩ : Fin n).succ) =
      of (fun i j : Fin k ↦ A i.succ j.succ - A i.castSucc j.succ) := by
    ext i j
    simp [A, Nat.add_assoc]
  rw [heq, ← det_eq_det_of_col_zero_eq_one A hA]
  exact hflag (k + 1) start (by omega)

/-- A lower triangular matrix is totally nonnegative if every minor on consecutive rows and
the first columns is positive. The condition includes the empty minor and allows every size
whose rows fit inside the matrix. -/
theorem isTotallyNonneg_of_lowerTriangular_of_initialColumnMinors_pos {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}
    (L : Matrix (Fin n) (Fin n) K) (htri : L.IsLowerTriangular)
    (hflag : ∀ (k start : ℕ) (h : start + k ≤ n),
      0 < (L.submatrix (fun i : Fin k ↦ Fin.castLE h (Fin.natAdd start i))
        (Fin.castLE (by omega))).det) :
    L.IsTotallyNonneg := by
  induction n with
  | zero =>
    intro k rows cols _ _
    cases k with
    | zero => simp
    | succ k => exact Fin.elim0 (rows 0)
  | succ n ih =>
    -- Use entrywise notation for these submatrices in the elimination helpers.
    have hflag' (k start : ℕ) (h : start + k ≤ n + 1) :
        0 < (of fun i j : Fin k ↦ L ⟨start + i.val, by omega⟩ ⟨j.val, by omega⟩).det := by
      simpa only [submatrix, Fin.castLE, Fin.natAdd] using hflag k start h
    have hcol : ∀ i, 0 < L i 0 := fun i ↦ by
      simpa using hflag' 1 i.val (by omega)
    let L₁ := of fun i j ↦ L i j / L i 0
    have hcol₁ : ∀ i, L₁ i 0 = 1 := fun i ↦ div_self (hcol i).ne'
    have htri₁ : L₁.IsLowerTriangular := fun i j hij ↦ by simp [L₁, htri hij]
    let M := of fun i j : Fin n ↦ L₁ i.succ j.succ - L₁ i.castSucc j.succ
    have htriM : M.IsLowerTriangular := fun i j hij ↦ by
      have hs : i.succ < j.succ := Fin.succ_lt_succ_iff.mpr hij
      have hs' : i.castSucc < j.succ := lt_trans Fin.castSucc_lt_succ hs
      have hz : L₁ i.succ j.succ = 0 := htri₁ hs
      have hz' : L₁ i.castSucc j.succ = 0 := htri₁ hs'
      simp [M, hz, hz']
    have hM : M.IsTotallyNonneg := by
      apply ih M htriM
      simpa only [submatrix, Fin.castLE, Fin.natAdd, M, of_apply] using
        initialColumnMinors_pos_rowDiff L₁ hcol₁
          (initialColumnMinors_pos_rowNormalize L hcol hflag')
    have hL₁ : L₁.IsTotallyNonneg := by
      rw [eq_lowerOnes_mul_cornerBlockSucc L₁ hcol₁ (fun j ↦ htri₁ (Fin.succ_pos j))]
      exact isTotallyNonneg_lowerOnes.mul (hM.cornerBlockSucc zero_le_one)
    have heq : L = diagonal (fun i ↦ L i 0) * L₁ := by
      ext i j
      simp [diagonal_mul, L₁, mul_div_cancel₀ _ (hcol i).ne']
    rw [heq]
    exact (IsTotallyNonneg.diagonal (fun i ↦ (hcol i).le)).mul hL₁

end Matrix
