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
realized as the first columns of an invertible matrix and the last rows of its inverse.
Changing bases independently in the two frames multiplies the determinant by the column
change determinant and divides it by the row change determinant.
-/

public section

namespace Matrix

variable {R b a : Type*} [Fintype b] [Fintype a] [DecidableEq b] [DecidableEq a]

/-- The first rows of `k⁻¹` form a left inverse to the first columns of `k`. -/
@[simp]
theorem GeneralLinearGroup.toRows₁_inv_mul_toCols₁ [Semiring R] (k : GL (b ⊕ a) R) :
    k⁻¹.val.toRows₁ * k.val.toCols₁ = 1 := by
  simpa only [toRows₁, toCols₁, submatrix, id_eq] using
    submatrix_mul_submatrix_eq_one Sum.inl_injective (Units.inv_mul k)

/-- The last rows of `k⁻¹` form a left inverse to the last columns of `k`. -/
@[simp]
theorem GeneralLinearGroup.toRows₂_inv_mul_toCols₂ [Semiring R] (k : GL (b ⊕ a) R) :
    k⁻¹.val.toRows₂ * k.val.toCols₂ = 1 := by
  simpa only [toRows₂, toCols₂, submatrix, id_eq] using
    submatrix_mul_submatrix_eq_one Sum.inr_injective (Units.inv_mul k)

/-- The last rows of `k⁻¹` annihilate the first columns of `k`. -/
@[simp]
theorem GeneralLinearGroup.toRows₂_inv_mul_toCols₁ [Semiring R] (k : GL (b ⊕ a) R) :
    k⁻¹.val.toRows₂ * k.val.toCols₁ = 0 := by
  calc
    _ = (k⁻¹.val * k.val).toBlocks₂₁ :=
      submatrix_mul_equiv _ _ Sum.inr (Equiv.refl _) Sum.inl
    _ = 0 := by rw [Units.inv_mul, toBlocks₂₁_one]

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

/-- The column frames and the complementary inverse row frames of two invertible matrices
are related by independent changes of basis exactly when the cross pairing vanishes. -/
theorem GeneralLinearGroup.exists_toCols₁_eq_mul_and_toRows₂_inv_eq_mul_iff
    (g k : GL (b ⊕ a) R) :
    (∃ (u : GL b R) (v : GL a R),
      g.val.toCols₁ = k.val.toCols₁ * u.val ∧ g⁻¹.val.toRows₂ = v.val * k⁻¹.val.toRows₂) ↔
    g⁻¹.val.toRows₂ * k.val.toCols₁ = 0 := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨u, v, -, hv⟩
    rw [hv, Matrix.mul_assoc, k.toRows₂_inv_mul_toCols₁, Matrix.mul_zero]
  let t := g⁻¹ * k
  have h₂₁ : t.val.toBlocks₂₁ = 0 := by
    simp only [t, Units.val_mul]
    -- The lower-left block and the two frames are submatrices picked out by the sum inclusions.
    exact (submatrix_mul_equiv _ _ Sum.inr (Equiv.refl _) Sum.inl).symm.trans h
  have ht : t.val = fromBlocks t.val.toBlocks₁₁ t.val.toBlocks₁₂ 0 t.val.toBlocks₂₂ := by
    rw [← h₂₁, fromBlocks_toBlocks]
  have hd : IsUnit (t.val.toBlocks₁₁.det * t.val.toBlocks₂₂.det) := by
    rw [← det_fromBlocks_zero₂₁ _ t.val.toBlocks₁₂, ← ht]
    exact t.det.isUnit
  have hunit := (Commute.all _ _).isUnit_mul_iff.mp hd
  let u := GeneralLinearGroup.mk'' _ hunit.1
  let v := GeneralLinearGroup.mk'' _ hunit.2
  have hu : u.val = t.val.toBlocks₁₁ := GeneralLinearGroup.val_mk'' _ _
  have hv : v.val = t.val.toBlocks₂₂ := GeneralLinearGroup.val_mk'' _ _
  have hcol : k.val.toCols₁ = g.val.toCols₁ * u.val := by
    rw [← mul_inv_cancel_left g k, Units.val_mul, toCols₁_mul]
    -- Use the upper-triangular shape of `g⁻¹ * k` for its first columns.
    have he : t.val.toCols₁ = fromRows u.val 0 :=
      toCols₁_eq_fromRows_iff.mpr ⟨hu.symm, h₂₁⟩
    rw [he, ← fromCols_toCols g.val, fromCols_mul_fromRows, Matrix.mul_zero, add_zero,
      toCols₁_fromCols]
  refine ⟨u⁻¹, v, ?_, ?_⟩
  · rw [hcol, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  · have he : t.val.toRows₂ = fromCols 0 v.val := by
      nth_rw 1 [ht]
      rw [← fromRows_fromCols_eq_fromBlocks, toRows₂_fromRows, hv]
    have htk : g⁻¹ = t * k⁻¹ := (mul_inv_cancel_right _ _).symm
    rw [htk, Units.val_mul, toRows₂_mul, he, ← fromRows_toRows k⁻¹.val,
      fromCols_mul_fromRows, Matrix.zero_mul, zero_add, toRows₂_fromRows]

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
    k.toRows₁_inv_mul_toCols₁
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
