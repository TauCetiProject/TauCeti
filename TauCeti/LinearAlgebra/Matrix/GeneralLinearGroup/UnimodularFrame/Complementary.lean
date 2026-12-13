/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Determinant.RowCompletion
import TauCeti.Data.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic

/-!
# Complementary split frames

A split column frame and an annihilating split row frame of complementary sizes can be
realized as the first columns of an invertible matrix and the last rows of its inverse. In
particular a column frame with invertible first square block, and a row frame with invertible
last square block, are such frames.
Changing bases independently in the two frames multiplies the determinant by the column
change determinant and divides it by the row change determinant.
-/

public section

namespace Matrix

variable {R b a : Type*} [Fintype b] [Fintype a] [DecidableEq b] [DecidableEq a]

variable [CommRing R]

/-- A split column frame and a split row frame that annihilates it have a common invertible
completion: they are the first columns of `g` and the last rows of `g⁻¹`, respectively. -/
theorem exists_toCols₁_eq_and_toRows₂_inv_eq (Y : Matrix (b ⊕ a) b R)
    (X : Matrix a (b ⊕ a) R) {L : Matrix b (b ⊕ a) R} {B : Matrix (b ⊕ a) a R}
    (hL : L * Y = 1) (hB : X * B = 1) (hXY : X * Y = 0) :
    ∃ g : GL (b ⊕ a) R, (g : Matrix (b ⊕ a) (b ⊕ a) R).toCols₁ = Y ∧
      (↑g⁻¹ : Matrix (b ⊕ a) (b ⊕ a) R).toRows₂ = X := by
  have hblock : fromRows L X * fromCols Y B = fromBlocks 1 (L * B) 0 1 := by
    rw [fromRows_mul_fromCols, hL, hXY, hB]
  have hdet : (fromRows L X).det * (fromCols Y B).det = 1 := by
    rw [← det_mul, hblock, det_fromBlocks_zero₂₁, det_one, one_mul, det_one]
  let k := GeneralLinearGroup.mk'' (fromRows L X) (IsUnit.of_mul_eq_one _ hdet)
  have hk : (k : Matrix (b ⊕ a) (b ⊕ a) R) = fromRows L X :=
    GeneralLinearGroup.val_mk'' _ _
  have hY : (k : Matrix (b ⊕ a) (b ⊕ a) R) * Y =
      (1 : Matrix (b ⊕ a) (b ⊕ a) R).toCols₁ := by
    rw [hk, fromRows_mul, hL, hXY]
    ext (i | i) j <;> simp [Matrix.one_apply]
  refine ⟨k⁻¹, ?_, by rw [inv_inv, hk, toRows₂_fromRows]⟩
  have h := congrArg (fun M ↦ (↑k⁻¹ : Matrix (b ⊕ a) (b ⊕ a) R) * M) hY
  rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] at h
  rw [h]
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply]

/-- A column frame whose first square block is invertible is the first columns of an invertible
matrix. -/
theorem exists_toCols₁_eq_of_isUnit_det_toRows₁ (y : Matrix (b ⊕ a) b R)
    (hy : IsUnit y.toRows₁.det) :
    ∃ g : GL (b ⊕ a) R, (g : Matrix (b ⊕ a) (b ⊕ a) R).toCols₁ = y := by
  -- Complete `y = (y₁; y₂)` by the row frame `(-y₂ y₁⁻¹ 1)`, which annihilates it.
  have hy' := fromRows_toRows y
  obtain ⟨g, hg, -⟩ := exists_toCols₁_eq_and_toRows₂_inv_eq y
    (fromCols (-(y.toRows₂ * y.toRows₁⁻¹)) 1) (L := fromCols y.toRows₁⁻¹ 0)
    (B := fromRows 0 1)
    (by rw [← hy', fromCols_mul_fromRows]; simp [nonsing_inv_mul _ hy])
    (by simp [fromCols_mul_fromRows])
    (by rw [← hy', fromCols_mul_fromRows]
        simp [Matrix.mul_assoc, nonsing_inv_mul _ hy])
  exact ⟨g, hg⟩

/-- A row frame whose last square block is invertible is the last rows of the inverse of an
invertible matrix. -/
theorem exists_toRows₂_inv_eq_of_isUnit_det_toCols₂ (x : Matrix a (b ⊕ a) R)
    (hx : IsUnit x.toCols₂.det) :
    ∃ g : GL (b ⊕ a) R, (↑g⁻¹ : Matrix (b ⊕ a) (b ⊕ a) R).toRows₂ = x := by
  -- Complete `x = (x₁ x₂)` by the column frame `(1; -x₂⁻¹ x₁)`, which it annihilates.
  have hx' := fromCols_toCols x
  obtain ⟨g, -, hg⟩ := exists_toCols₁_eq_and_toRows₂_inv_eq
    (fromRows 1 (-(x.toCols₂⁻¹ * x.toCols₁))) x (L := fromCols 1 0)
    (B := fromRows 0 x.toCols₂⁻¹)
    (by simp [fromCols_mul_fromRows])
    (by rw [← hx', fromCols_mul_fromRows]; simp [mul_nonsing_inv _ hx])
    (by rw [← hx', fromCols_mul_fromRows]
        simp [← Matrix.mul_assoc, mul_nonsing_inv _ hx])
  exact ⟨g, hg⟩

/-- The determinant ratio of two invertible completions depends only on the changes of bases
in their complementary columns and inverse rows. The changes need not be given as units. -/
theorem GeneralLinearGroup.det_mul_det_eq_det_mul_det_of_toCols₁_eq_mul_of_toRows₂_inv_eq_mul
    (g k : GL (b ⊕ a) R) (u : Matrix b b R) (v : Matrix a a R)
    (hY : (g : Matrix (b ⊕ a) (b ⊕ a) R).toCols₁ =
      (k : Matrix (b ⊕ a) (b ⊕ a) R).toCols₁ * u)
    (hX : (↑g⁻¹ : Matrix (b ⊕ a) (b ⊕ a) R).toRows₂ =
      v * (↑k⁻¹ : Matrix (b ⊕ a) (b ⊕ a) R).toRows₂) :
    v.det * (g : Matrix (b ⊕ a) (b ⊕ a) R).det =
      (k : Matrix (b ⊕ a) (b ⊕ a) R).det * u.det := by
  let S := (↑k⁻¹ : Matrix (b ⊕ a) (b ⊕ a) R).toRows₁
  have hS : S * (k : Matrix (b ⊕ a) (b ⊕ a) R).toCols₁ = 1 :=
    submatrix_mul_submatrix_eq_one Sum.inl_injective (Units.inv_mul k)
  have hstack : fromRows S (↑g⁻¹ : Matrix (b ⊕ a) (b ⊕ a) R).toRows₂ =
      fromBlocks (1 : Matrix b b R) 0 0 v * (↑k⁻¹ : Matrix (b ⊕ a) (b ⊕ a) R) := by
    have he := congrArg (fromBlocks (1 : Matrix b b R) 0 0 v * ·)
      (fromRows_toRows (↑k⁻¹ : Matrix (b ⊕ a) (b ⊕ a) R))
    simpa only [hX, S, fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.zero_mul,
      add_zero, zero_add] using he
  have h := det_fromRows_toRows₂_inv_mul_det S g
  rw [hstack, det_mul, det_fromBlocks_zero₂₁, det_one, one_mul, hY, ← Matrix.mul_assoc,
    hS, Matrix.one_mul] at h
  have hk : (k : Matrix (b ⊕ a) (b ⊕ a) R).det *
      (↑k⁻¹ : Matrix (b ⊕ a) (b ⊕ a) R).det = 1 := by
    rw [← det_mul, Units.mul_inv, det_one]
  calc
    v.det * (g : Matrix (b ⊕ a) (b ⊕ a) R).det =
        ((k : Matrix (b ⊕ a) (b ⊕ a) R).det * (↑k⁻¹ : Matrix (b ⊕ a) (b ⊕ a) R).det) *
          (v.det * (g : Matrix (b ⊕ a) (b ⊕ a) R).det) := by rw [hk, one_mul]
    _ = (k : Matrix (b ⊕ a) (b ⊕ a) R).det *
        (v.det * (↑k⁻¹ : Matrix (b ⊕ a) (b ⊕ a) R).det *
          (g : Matrix (b ⊕ a) (b ⊕ a) R).det) := by ac_rfl
    _ = _ := by rw [h]

end Matrix
