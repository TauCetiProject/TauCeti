/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Block

/-!
# Rows and columns of block-diagonal matrices

A matrix `A` changes a family of vectors `v` to the family `i ↦ ∑ j, A i j • v j`. For a
block-diagonal matrix, the vector in the row `⟨e, i⟩` only involves the block of the label `e`.
Likewise the sum of a row or of a column of a block-diagonal matrix only involves its block.

This file only depends on Mathlib. It is separate from `TauCeti.Data.Matrix.Block`, which has the
analogous statement `Matrix.sum_smul_fromBlocks_zero₁₂_zero₂₁` for two blocks, because a large part
of the library imports that file.

## Main results

* `Matrix.sum_blockDiagonal'_smul`: a row of a block-diagonal matrix, applied to a family of
  vectors, is the row of its block, applied to the vectors of that block.
* `Matrix.sum_blockDiagonal'_row` and `Matrix.sum_blockDiagonal'_col`: the sum of a row, or of a
  column, of a block-diagonal matrix is the sum of that row, or column, of its block.
-/

public section

namespace Matrix

/-- A block-diagonal matrix, applied to a family of vectors, only involves the block of the row's
label `e`. -/
theorem sum_blockDiagonal'_smul {R o M : Type*} [Zero R] [DecidableEq o] [Fintype o]
    [AddCommMonoid M] [SMulWithZero R M] {m n : o → Type*} [∀ e, Fintype (n e)]
    (A : ∀ e, Matrix (m e) (n e) R) (v : (Σ e, n e) → M) (e : o) (i : m e) :
    ∑ x, blockDiagonal' A ⟨e, i⟩ x • v x = ∑ j, A e i j • v ⟨e, j⟩ := by
  rw [Fintype.sum_sigma, Fintype.sum_eq_single e fun e' he' ↦ Finset.sum_eq_zero fun _ _ ↦ by
    rw [blockDiagonal'_apply_ne _ _ _ he'.symm, zero_smul]]
  simp only [blockDiagonal'_apply_eq]

/-- The sum of a row of a block-diagonal matrix is the sum of that row of its block. -/
@[simp]
theorem sum_blockDiagonal'_row {R o : Type*} [AddCommMonoid R] [DecidableEq o] [Fintype o]
    {m n : o → Type*} [∀ e, Fintype (n e)] (A : ∀ e, Matrix (m e) (n e) R) (e : o) (i : m e) :
    ∑ x, blockDiagonal' A ⟨e, i⟩ x = ∑ j, A e i j := by
  rw [Fintype.sum_sigma, Fintype.sum_eq_single e fun e' he' ↦
    Finset.sum_eq_zero fun j _ ↦ blockDiagonal'_apply_ne A i j he'.symm]
  simp only [blockDiagonal'_apply_eq]

/-- The sum of a column of a block-diagonal matrix is the sum of that column of its block. -/
@[simp]
theorem sum_blockDiagonal'_col {R o : Type*} [AddCommMonoid R] [DecidableEq o] [Fintype o]
    {m n : o → Type*} [∀ e, Fintype (m e)] (A : ∀ e, Matrix (m e) (n e) R) (e : o) (j : n e) :
    ∑ x, blockDiagonal' A x ⟨e, j⟩ = ∑ i, A e i j := by
  simpa only [← blockDiagonal'_transpose, transpose_apply] using
    sum_blockDiagonal'_row (fun e ↦ (A e)ᵀ) e j

end Matrix
