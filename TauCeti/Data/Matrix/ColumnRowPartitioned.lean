/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Block rows and columns of products

Taking full rows or columns commutes with multiplication on the opposite side. In particular,
the first columns of a product with a block upper triangular right factor use only the first
columns of the left factor and the leading block of the right factor.
-/

public section

namespace Matrix

/-- Taking the second block of rows commutes with right multiplication. -/
@[simp] theorem toRows₂_mul {R a b m n : Type*} [AddCommMonoid R] [Mul R] [Fintype m]
    (M : Matrix (a ⊕ b) m R) (N : Matrix m n R) : (M * N).toRows₂ = M.toRows₂ * N := by
  ext i j
  simp only [toRows₂_apply, Matrix.mul_apply]

/-- Taking the first block of columns commutes with left multiplication. -/
@[simp] theorem toCols₁_mul {R a b m n : Type*} [AddCommMonoid R] [Mul R] [Fintype m]
    (M : Matrix n m R) (N : Matrix m (a ⊕ b) R) : (M * N).toCols₁ = M * N.toCols₁ := by
  ext i j
  simp only [toCols₁_apply, Matrix.mul_apply]

/-- The first columns of a product with a block upper triangular matrix depend only on its
upper-left block and on the first columns of the left factor. -/
theorem toCols₁_mul_fromBlocks_zero₂₁ {R m b a c d : Type*} [NonUnitalNonAssocSemiring R]
    [Fintype b] [Fintype a] (M : Matrix m (b ⊕ a) R) (H : Matrix b c R)
    (B : Matrix b d R) (D : Matrix a d R) :
    (M * fromBlocks H B 0 D).toCols₁ = M.toCols₁ * H := by
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type]

end Matrix
