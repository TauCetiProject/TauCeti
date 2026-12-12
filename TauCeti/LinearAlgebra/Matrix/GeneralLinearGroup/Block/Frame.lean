/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Complementary blocks of invertible matrices

The first columns of an invertible matrix and the last rows of its inverse give
complementary column and row frames. These lemmas describe how the frames change
under left multiplication and under independent changes of basis in the two blocks.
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

/-- The first rows of `k⁻¹` form a left inverse to the first columns of `k`. -/
@[simp]
theorem toRows₁_inv_mul_toCols₁ (k : GL (b ⊕ a) R) :
    k⁻¹.val.toRows₁ * k.val.toCols₁ = 1 := by
  calc
    -- These projections are submatrices selecting the first summand by `Sum.inl`.
    _ = (k⁻¹.val * k.val).toBlocks₁₁ :=
      Matrix.submatrix_mul_equiv _ _ Sum.inl (Equiv.refl _) Sum.inl
    _ = 1 := by rw [Units.inv_mul, toBlocks₁₁_one]

/-- The last rows of `k⁻¹` annihilate the first columns of `k`. -/
@[simp]
theorem toRows₂_inv_mul_toCols₁ (k : GL (b ⊕ a) R) :
    k⁻¹.val.toRows₂ * k.val.toCols₁ = 0 := by
  rw [← toCols₁_mul, k.toRows₂_coe_inv_mul_self]
  -- Selecting the first columns of the last rows gives the lower-left block.
  exact toBlocks₂₁_one

/-- The last rows of `k⁻¹` form a left inverse to the last columns of `k`. -/
@[simp]
theorem toRows₂_inv_mul_toCols₂ (k : GL (b ⊕ a) R) :
    k⁻¹.val.toRows₂ * k.val.toCols₂ = 1 := by
  calc
    -- These projections are submatrices selecting the last summand by `Sum.inr`.
    _ = (k⁻¹.val * k.val).toBlocks₂₂ :=
      Matrix.submatrix_mul_equiv _ _ Sum.inr (Equiv.refl _) Sum.inr
    _ = 1 := by rw [Units.inv_mul, toBlocks₂₂_one]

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

/-- The column frames and the complementary inverse row frames of two invertible matrices
are related by independent changes of basis exactly when the cross pairing vanishes. -/
theorem exists_toCols₁_eq_mul_and_toRows₂_inv_eq_mul_iff (g k : GL (b ⊕ a) R) :
    (∃ (u : GL b R) (v : GL a R),
      g.val.toCols₁ = k.val.toCols₁ * u.val ∧ g⁻¹.val.toRows₂ = v.val * k⁻¹.val.toRows₂) ↔
    g⁻¹.val.toRows₂ * k.val.toCols₁ = 0 := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨u, v, -, hv⟩
    rw [hv, Matrix.mul_assoc, k.toRows₂_inv_mul_toCols₁, Matrix.mul_zero]
  let t := g⁻¹ * k
  have h₂₁ : t.val.toBlocks₂₁ = 0 := by
    rw [Units.val_mul]
    calc
      -- The lower-left block selects `Sum.inr` rows and `Sum.inl` columns.
      _ = g⁻¹.val.toRows₂ * k.val.toCols₁ :=
        (Matrix.submatrix_mul_equiv _ _ Sum.inr (Equiv.refl _) Sum.inl).symm
      _ = 0 := h
  have ht : t.val = fromBlocks t.val.toBlocks₁₁ t.val.toBlocks₁₂ 0 t.val.toBlocks₂₂ := by
    rw [← h₂₁, fromBlocks_toBlocks]
  have hunit := t.isUnit
  rw [ht, isUnit_fromBlocks_zero₂₁] at hunit
  let u := hunit.1.unit
  let v := hunit.2.unit
  have hu : u.val = t.val.toBlocks₁₁ := hunit.1.unit_spec
  have hv : v.val = t.val.toBlocks₂₂ := hunit.2.unit_spec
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
  · simpa only [← Matrix.mul_assoc, g.toRows₁_inv_mul_toCols₁, Matrix.one_mul] using
      congrArg (g⁻¹.val.toRows₁ * ·) (hv.1.symm.trans hcol)

end CommRing

end Matrix.GeneralLinearGroup
