/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Congruences of block diagonal matrices

Multiplying a block diagonal matrix by a stack of row blocks multiplies each row block
separately. Congruence by the stack then sums the congruences of the individual blocks.
The results cover both a pair assembled with `Matrix.fromRows` and an indexed family
assembled with `Matrix.rowStack`.
-/

public section

namespace Matrix

/-- Congruence of a two-block diagonal matrix by a stacked pair adds the two congruences. -/
theorem conjTranspose_fromRows_mul_fromBlocks_mul_fromRows {R m n j : Type*}
    [NonUnitalNonAssocSemiring R] [Star R] [Fintype m] [Fintype n]
    (V : Matrix m j R) (W : Matrix n j R) (A : Matrix m m R) (B : Matrix n n R) :
    (fromRows V W)ᴴ * fromBlocks A 0 0 B * fromRows V W = Vᴴ * A * V + Wᴴ * B * W := by
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type]

variable {R m n k ι : Type*}

/-- Stack a family of matrices with common row and column types into a matrix with rows
indexed by pairs of a row and a family index. -/
def rowStack (K : ι → Matrix m n R) : Matrix (m × ι) n R :=
  of fun p j ↦ K p.2 p.1 j

/-- An entry of a row stack is the corresponding entry of the selected row block. -/
@[simp]
theorem rowStack_apply (K : ι → Matrix m n R) (p : m × ι) (j : n) :
    rowStack K p j = K p.2 p.1 j :=
  (rfl)

/-- Right multiplication of a row stack multiplies every row block by the same matrix. -/
@[simp]
theorem rowStack_mul [AddCommMonoid R] [Mul R] [Fintype n]
    (K : ι → Matrix m n R) (B : Matrix n k R) :
    rowStack K * B = rowStack (fun j ↦ K j * B) := by
  ext i j
  simp only [Matrix.mul_apply, rowStack_apply]

/-- Left multiplication by a block diagonal matrix acts on each row block separately. -/
@[simp]
theorem blockDiagonal_mul_rowStack [NonUnitalNonAssocSemiring R]
    [Fintype k] [Fintype ι] [DecidableEq ι] (A : ι → Matrix m k R) (K : ι → Matrix k n R) :
    blockDiagonal A * rowStack K = rowStack (fun j ↦ A j * K j) := by
  ext ⟨i, a⟩ j
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockDiagonal_apply, rowStack_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [hb.symm]
  · simp

/-- The product of the conjugate transpose of one row stack with another sums the
products of the corresponding blocks. -/
theorem conjTranspose_rowStack_mul_rowStack [AddCommMonoid R] [Mul R] [Star R]
    [Fintype m] [Fintype ι] (K : ι → Matrix m n R) (L : ι → Matrix m k R) :
    (rowStack K)ᴴ * rowStack L = ∑ j, (K j)ᴴ * L j := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
    rowStack_apply]
  rw [Finset.sum_comm]

/-- Congruence of a block diagonal matrix by a row stack sums the blockwise congruences. -/
theorem conjTranspose_rowStack_mul_blockDiagonal_mul_rowStack [NonUnitalSemiring R] [Star R]
    [Fintype m] [Fintype ι] [DecidableEq ι] (K : ι → Matrix m n R) (A : ι → Matrix m m R) :
    (rowStack K)ᴴ * blockDiagonal A * rowStack K = ∑ j, (K j)ᴴ * A j * K j := by
  simp only [Matrix.mul_assoc, blockDiagonal_mul_rowStack, conjTranspose_rowStack_mul_rowStack]

end Matrix
