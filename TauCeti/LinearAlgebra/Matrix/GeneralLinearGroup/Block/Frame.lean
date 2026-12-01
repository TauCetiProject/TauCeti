/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary

/-!
# Complementary blocks of invertible matrices

The first columns of an invertible matrix and the last rows of its inverse give
complementary column and row frames. These lemmas describe how the frames change
under left multiplication and under independent changes of basis in the two blocks.
-/

public section

open Matrix
open scoped MatrixGroups
open TauCeti (fromBlocksGL coe_fromBlocksGL)

namespace Matrix.GeneralLinearGroup

section Semiring

variable {R a b : Type*} [Semiring R] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- Left multiplication transforms the inverse's last rows by right multiplication by the
inverse of the left factor. -/
theorem toRows₂_coe_inv_mul (g k : GL (b ⊕ a) R) :
    (↑(g * k)⁻¹ : Matrix (b ⊕ a) (b ⊕ a) R).toRows₂ = k⁻¹.val.toRows₂ * g⁻¹.val := by
  rw [_root_.mul_inv_rev, Units.val_mul]
  change (k⁻¹.val * g⁻¹.val).submatrix Sum.inr id = k⁻¹.val.submatrix Sum.inr id * g⁻¹.val
  rw [submatrix_mul _ _ Sum.inr id id Function.bijective_id, submatrix_id_id]

/-- The last rows of the inverse, multiplied by the original matrix, are the last rows of the
identity. -/
theorem toRows₂_coe_inv_mul_self (g : GL (b ⊕ a) R) :
    g⁻¹.val.toRows₂ * g.val = (1 : Matrix (b ⊕ a) (b ⊕ a) R).toRows₂ := by
  simpa only [inv_inv, inv_mul_cancel, inv_one, Units.val_one] using
    (toRows₂_coe_inv_mul g⁻¹ g).symm

/-- Two matrices have the same last rows of their inverses exactly when their relative
matrix has the last rows of the identity. -/
theorem toRows₂_coe_inv_eq_iff (g k : GL (b ⊕ a) R) :
    g⁻¹.val.toRows₂ = k⁻¹.val.toRows₂ ↔
      (g⁻¹ * k).val.toRows₂ = (1 : Matrix (b ⊕ a) (b ⊕ a) R).toRows₂ := by
  have h := toRows₂_coe_inv_mul k⁻¹ g
  simp only [_root_.mul_inv_rev, inv_inv] at h
  rw [h, ← toRows₂_coe_inv_mul_self k]
  exact ⟨fun h ↦ congrArg (· * k.val) h, fun h ↦ by
    simpa only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] using
      congrArg (· * k⁻¹.val) h⟩

end Semiring

section Ring

variable {R a b : Type*} [Ring R] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- A block-diagonal change of basis acts on the first columns by its first block. -/
@[simp↓] -- Apply before simp expands the underlying product of units.
theorem toCols₁_coe_mul_fromBlocksGL (g : GL (b ⊕ a) R) (h : GL b R) (k : GL a R) :
    (g * fromBlocksGL (h, k)).val.toCols₁ = g.val.toCols₁ * h.val := by
  rw [Units.val_mul, coe_fromBlocksGL, ← fromCols_toCols g.val, fromCols_mul_fromBlocks]
  simp

/-- A block-diagonal change of basis acts on the inverse's last rows by the inverse
of its second block. -/
@[simp↓] -- Apply before simp expands the underlying inverse product.
theorem toRows₂_coe_inv_mul_fromBlocksGL (g : GL (b ⊕ a) R) (h : GL b R) (k : GL a R) :
    (↑(g * fromBlocksGL (h, k))⁻¹ : Matrix (b ⊕ a) (b ⊕ a) R).toRows₂ =
      k⁻¹.val * g⁻¹.val.toRows₂ := by
  rw [_root_.mul_inv_rev, Units.val_mul, ← map_inv, Prod.inv_mk, coe_fromBlocksGL,
    ← fromRows_toRows g⁻¹.val, fromBlocks_mul_fromRows]
  simp

end Ring

end Matrix.GeneralLinearGroup

namespace TauCeti

/-- The determinant of a block-diagonal unit is the product of its block determinants. -/
theorem det_fromBlocksGL {R a b : Type*} [CommRing R]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (h : GL b R) (k : GL a R) :
    (fromBlocksGL (h, k) : Matrix (b ⊕ a) (b ⊕ a) R).det = h.val.det * k.val.det := by
  rw [coe_fromBlocksGL, det_fromBlocks_zero₂₁]

end TauCeti
