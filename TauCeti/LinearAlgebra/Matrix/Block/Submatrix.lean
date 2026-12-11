/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Reordered columns of an invertible matrix scaled by a block diagonal matrix

Let `g ∈ GL_m(R)` and `e : q ⊕ n → m`. If the columns of `g` reordered by `e` are the columns `F`
multiplied on the right by `diag(x, 1)` for some `x ∈ GL_q(R)`, then `g⁻¹ F` is the permutation
matrix of `e` (the columns of `1` reordered by `e`) followed by `diag(x⁻¹, 1)`
(`Matrix.inv_mul_eq_submatrix_one_mul_fromBlocks`).
-/

public section

namespace Matrix

/-- If the columns of `g ∈ GL_m(R)`, reordered by `e`, are `F diag(x, 1)`, then `g⁻¹ F` is the
permutation matrix of `e` followed by `diag(x⁻¹, 1)`. -/
theorem inv_mul_eq_submatrix_one_mul_fromBlocks {R m q n : Type*} [Semiring R] [Fintype m]
    [DecidableEq m] [Fintype q] [DecidableEq q] [Fintype n] [DecidableEq n] (g : GL m R)
    (x : GL q R) {F : Matrix m (q ⊕ n) R} {e : q ⊕ n → m}
    (hg : (g : Matrix m m R).submatrix id e = F * fromBlocks (x : Matrix q q R) 0 0 1) :
    (↑g⁻¹ : Matrix m m R) * F =
      (1 : Matrix m m R).submatrix id e * fromBlocks (↑x⁻¹ : Matrix q q R) 0 0 1 := by
  have hx : fromBlocks (x : Matrix q q R) 0 0 (1 : Matrix n n R) *
      fromBlocks (↑x⁻¹ : Matrix q q R) 0 0 1 = 1 := by
    simp [fromBlocks_multiply]
  rw [← Matrix.mul_one F, ← hx, ← Matrix.mul_assoc F, ← hg, ← Matrix.mul_assoc,
    ← submatrix_id_id (↑g⁻¹ : Matrix m m R), ← submatrix_mul _ _ id id e Function.bijective_id,
    Units.inv_mul]

end Matrix
