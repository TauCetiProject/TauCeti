/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import TauCeti.LinearAlgebra.Matrix.BlockSucc
import TauCeti.Logic.Equiv.Fin.Rotate

/-!
# Leading minors of rotated `blockSucc` products

When the last row of a matrix `y : Matrix (Fin (N + 1)) (Fin n) S` vanishes beyond column `0`,
cyclically rotating the rows of `blockSucc xᵀ * y` by `(finRotate (N + 1)).symm` moves that last
row to row `0`, where only the `(0, 0)` entry is nonzero. Cofactor expansion along row `0` reduces
the leading `(h' + 1) × (h' + 1)` minor to `y (Fin.last N) 0` times the leading `h' × h'` minor of
`(Equiv.Perm.permMatrix S (finRotate N).symm)ᵀ * (y_topᵀ * x)`, where `y_top` is the upper-left
`N × N` block of `y`.

## Main results

* `Matrix.det_submatrix_permMatrix_finRotate_symm_mul_blockSucc_mul`: cofactor reduction for the
  leading `(h' + 1)`-minor of
  `Equiv.Perm.permMatrix S (finRotate (N + 1)).symm * (blockSucc xᵀ * y)`
  when the last row of `y` vanishes beyond column `0`.

## Provenance

Adapted from the row-rotated minor reduction in `src/Lib/GLn/Branching/IntegralMap.lean` of
`grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC) at
revision `72fead1`, stated in terms of `Matrix.blockSucc` and `Equiv.Perm.permMatrix` over any
commutative ring.
-/

public section

open Finset

namespace Matrix

/-- When the last row of `y` vanishes beyond column `0`, the leading `(h' + 1)`-minor of
`Equiv.Perm.permMatrix S (finRotate (N + 1)).symm * (blockSucc xᵀ * y)` equals
`y (Fin.last N) ⟨0, hn⟩` times the leading `h'`-minor of
`(Equiv.Perm.permMatrix S (finRotate N).symm)ᵀ *`
`((y.submatrix Fin.castSucc (Fin.castLE hNn))ᵀ * x)`. -/
theorem det_submatrix_permMatrix_finRotate_symm_mul_blockSucc_mul {S : Type*} [CommRing S]
    {N n h' : ℕ} (hNn : N ≤ n) (hn : 0 < n) (hh' : h' < N)
    (x : Matrix (Fin N) (Fin N) S) (y : Matrix (Fin (N + 1)) (Fin n) S)
    (hy : ∀ j : Fin n, 0 < (j : ℕ) → y (Fin.last N) j = 0) :
    ((Equiv.Perm.permMatrix S (finRotate (N + 1)).symm * (blockSucc xᵀ * y)).submatrix
      (fun a : Fin (h' + 1) ↦ ⟨a.val, by omega⟩) (fun b : Fin (h' + 1) ↦ ⟨b.val, by omega⟩)).det =
      y (Fin.last N) ⟨0, hn⟩ *
        (((Equiv.Perm.permMatrix S (finRotate N).symm)ᵀ *
            ((y.submatrix Fin.castSucc (Fin.castLE hNn))ᵀ * x)).submatrix
          (fun a : Fin h' ↦ ⟨a.val, by omega⟩) (fun b : Fin h' ↦ ⟨b.val, by omega⟩)).det := by
  have hcol (j : Fin n) (i : Fin (N + 1)) :
      (blockSucc xᵀ * y) i j =
        Fin.snoc (α := fun _ ↦ S) (xᵀ *ᵥ fun c ↦ y c.castSucc j) (y (Fin.last N) j) i := by
    have hc := congrFun (Matrix.col_mul_eq_mulVec_col (M := blockSucc xᵀ) (N := y) (i := j)) i
    simpa only [Matrix.col_apply, Matrix.blockSucc_mulVec, Fin.init_def] using hc
  set M : Matrix (Fin (h' + 1)) (Fin (h' + 1)) S :=
    (Equiv.Perm.permMatrix S (finRotate (N + 1)).symm * (blockSucc xᵀ * y)).submatrix
      (fun a : Fin (h' + 1) ↦ ⟨a.val, by omega⟩) (fun b : Fin (h' + 1) ↦ ⟨b.val, by omega⟩)
  have hM (a b : Fin (h' + 1)) :
      M a b =
        (blockSucc xᵀ * y) ((finRotate (N + 1)).symm ⟨a.val, by omega⟩) ⟨b.val, by omega⟩ := by
    simp only [M, submatrix_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, id_eq]
  rw [det_succ_row_zero, Fin.sum_univ_succ]
  have hrow0 (b : Fin (h' + 1)) : M 0 b = y (Fin.last N) ⟨b.val, by omega⟩ := by
    have hrot0 : (finRotate (N + 1)).symm ⟨(0 : Fin (h' + 1)).val, by omega⟩ = Fin.last N :=
      Fin.finRotate_symm_zero
    rw [hM, hrot0, hcol, Fin.snoc_last]
  have hzero (b : Fin h') : M 0 b.succ = 0 := by
    rw [hrow0, hy ⟨b.succ.val, by omega⟩ (Nat.succ_pos _)]
  simp only [hzero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero,
    one_mul, hrow0]
  congr 1; rw [← det_transpose]; congr 1; ext a b
  have hb_rot : (finRotate (N + 1)).symm ⟨b.val + 1, by omega⟩ =
      Fin.castSucc ⟨b.val, by omega⟩ :=
    Fin.finRotate_symm_succ ⟨b.val, by omega⟩
  have ha_rot : finRotate N ⟨a.val, by omega⟩ = ⟨a.val + 1, by omega⟩ := by
    cases N with
    | zero => omega
    | succ m => exact finRotate_of_lt (by omega)
  simp only [transpose_apply, submatrix_apply, hM, Fin.succAbove_zero, Fin.val_succ]
  rw [hb_rot, hcol, Fin.snoc_castSucc, Matrix.transpose_permMatrix, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_toPEquiv_mul, Equiv.Perm.inv_def, Equiv.symm_symm, submatrix_apply,
    id_eq, ha_rot]
  · simp only [mulVec, dotProduct, Matrix.mul_apply, transpose_apply, submatrix_apply,
      Fin.castLE_mk]
    exact Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
  · exact Fin.val_succ a

end Matrix
