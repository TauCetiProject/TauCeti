/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic

/-!
# Complementary blocks of invertible matrices

The first columns of an invertible matrix and the last rows of its inverse give
complementary column and row frames. These lemmas describe how the frames change
under left multiplication and under independent changes of basis in the two blocks.
The two first-block inverse identities follow `New.invFirstRows_mul_firstCols` in
[`grh-lean`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/LinearAlgebra/PartnerAlgebra.lean#L94-L99).
The comparison of two completions follows `New.Exchange.exists_firstCols_eq_mul_of_invLastRows_eq`
in `grh-lean`, `grh/src/New/Determinant/Chain/SquareLaw.lean` at revision `72fead1`.
-/

public section

open Matrix
open scoped MatrixGroups
open TauCeti (fromBlocksGL coe_fromBlocksGL)

namespace Matrix.GeneralLinearGroup

section Semiring

variable {R a b : Type*} [Semiring R] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- The first rows of the inverse are a left inverse of the original first columns. -/
@[simp↓] theorem toRows₁_coe_inv_mul_toCols₁ (k : GL (b ⊕ a) R) :
    k⁻¹.val.toRows₁ * k.val.toCols₁ = 1 := by
  have hr : k⁻¹.val.toRows₁ = k⁻¹.val.submatrix Sum.inl id := by
    ext i j
    simp only [toRows₁_apply, submatrix_apply, id_eq]
  have hc : k.val.toCols₁ = k.val.submatrix id Sum.inl := by
    ext i j
    simp only [toCols₁_apply, submatrix_apply, id_eq]
  rw [hr, hc]
  exact Matrix.submatrix_mul_submatrix_eq_one Sum.inl_injective (Units.inv_mul k)

/-- Left multiplication transforms the inverse's last rows by right multiplication by the
inverse of the left factor. -/
theorem toRows₂_coe_mul_inv_rev (g k : GL (b ⊕ a) R) :
    (↑(g * k)⁻¹ : Matrix (b ⊕ a) (b ⊕ a) R).toRows₂ = k⁻¹.val.toRows₂ * g⁻¹.val := by
  rw [_root_.mul_inv_rev, Units.val_mul]
  rw [Matrix.toRows₂_mul]

/-- The last rows of the inverse, multiplied by the original matrix, are the last rows of the
identity. -/
theorem toRows₂_coe_inv_mul_self (g : GL (b ⊕ a) R) :
    g⁻¹.val.toRows₂ * g.val = (1 : Matrix (b ⊕ a) (b ⊕ a) R).toRows₂ := by
  simpa only [inv_inv, inv_mul_cancel, inv_one, Units.val_one] using
    (toRows₂_coe_mul_inv_rev g⁻¹ g).symm

/-- Two matrices have the same last rows of their inverses exactly when their relative
matrix has the last rows of the identity. -/
theorem toRows₂_coe_inv_eq_iff (g k : GL (b ⊕ a) R) :
    g⁻¹.val.toRows₂ = k⁻¹.val.toRows₂ ↔
      (g⁻¹ * k).val.toRows₂ = (1 : Matrix (b ⊕ a) (b ⊕ a) R).toRows₂ := by
  have h := toRows₂_coe_mul_inv_rev k⁻¹ g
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
theorem toRows₂_coe_mul_fromBlocksGL_inv (g : GL (b ⊕ a) R) (h : GL b R) (k : GL a R) :
    (↑(g * fromBlocksGL (h, k))⁻¹ : Matrix (b ⊕ a) (b ⊕ a) R).toRows₂ =
      k⁻¹.val * g⁻¹.val.toRows₂ := by
  rw [_root_.mul_inv_rev, Units.val_mul, ← map_inv, Prod.inv_mk, coe_fromBlocksGL,
    ← fromRows_toRows g⁻¹.val, fromBlocks_mul_fromRows]
  simp

end Ring

section CommRing

variable {R a b : Type*} [CommRing R] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- If two invertible matrices have the same last rows in their inverses, their first
columns differ by a unique invertible change of basis, which accounts for the change in
determinant. -/
theorem existsUnique_toCols₁_eq_mul_of_toRows₂_inv_eq (g k : GL (b ⊕ a) R)
    (h : g⁻¹.val.toRows₂ = k⁻¹.val.toRows₂) :
    ∃! u : GL b R, k.val.toCols₁ = g.val.toCols₁ * u.val ∧ k.val.det = g.val.det * u.val.det := by
  let t := g⁻¹ * k
  have ht : g * t = k := mul_inv_cancel_left g k
  have hrow : t.val.toRows₂ = (1 : Matrix (b ⊕ a) (b ⊕ a) R).toRows₂ :=
    (g.toRows₂_coe_inv_eq_iff k).mp h
  -- Restrict the common last rows to each of the two column blocks.
  have h₂₁ : t.val.toBlocks₂₁ = 0 := by
    rw [← toBlocks₂₁_one]
    ext i j
    simpa only [toBlocks₂₁, of_apply, toRows₂_apply] using
      congrArg (fun M : Matrix a (b ⊕ a) R ↦ M i (Sum.inl j)) hrow
  have h₂₂ : t.val.toBlocks₂₂ = 1 := by
    rw [← toBlocks₂₂_one (n := b)]
    ext i j
    simpa only [toBlocks₂₂, of_apply, toRows₂_apply] using
      congrArg (fun M : Matrix a (b ⊕ a) R ↦ M i (Sum.inr j)) hrow
  let u := t.toBlocks₁₁GL h₂₁ h₂₂
  have hblock : t.val = fromBlocks u.val t.val.toBlocks₁₂ 0 1 := by
    rw [← h₂₁, ← h₂₂, coe_toBlocks₁₁GL, fromBlocks_toBlocks]
  have hcol : k.val.toCols₁ = g.val.toCols₁ * u.val := by
    rw [← ht, Units.val_mul, hblock, ← fromCols_toCols g.val, fromCols_mul_fromBlocks]
    simp
  refine ⟨u, ⟨hcol, ?_⟩, fun v hv ↦ Units.ext ?_⟩
  · rw [← ht, Units.val_mul, det_mul, hblock, det_fromBlocks_zero₂₁, det_one, mul_one]
  · exact Matrix.mul_right_injective_of_inv _ _ g.toRows₁_coe_inv_mul_toCols₁ (hv.1.symm.trans hcol)

end CommRing

end Matrix.GeneralLinearGroup

/-- For a matrix with unit determinant, the first rows of its inverse are a left inverse
of its first columns. -/
@[simp↓] theorem Matrix.toRows₁_inv_mul_toCols₁ {R a b : Type*} [CommRing R]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (M : Matrix (b ⊕ a) (b ⊕ a) R) (hM : IsUnit M.det) :
    M⁻¹.toRows₁ * M.toCols₁ = 1 := by
  obtain ⟨k, rfl⟩ := M.isUnit_iff_isUnit_det.mpr hM
  rw [← Matrix.coe_units_inv, GeneralLinearGroup.toRows₁_coe_inv_mul_toCols₁]
