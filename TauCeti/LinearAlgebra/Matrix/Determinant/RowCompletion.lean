/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import TauCeti.Data.Matrix.ColumnRowPartitioned
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Determinant.ComplementaryMinor

/-!
# Determinants of complementary row completions

Completing a family of rows by the last rows of an inverse matrix gives a determinant
whose product with the determinant of that matrix is the determinant of the pairings
with its first columns. This compares determinant characters on row and column frames.

For `g : GL (b ⊕ a) R`, the upper left `b × b` block of `g` has determinant `det g` times the
determinant of the lower right `a × a` block of `g⁻¹`
(`Matrix.GeneralLinearGroup.det_toBlocks₁₁`), the case of Jacobi's complementary-minor
identity `Matrix.det_submatrix_inr_eq_sign_mul_det_mul_det_submatrix_inl` with trivial
permutations.
-/

public section

namespace Matrix

variable {R b a : Type*} [CommRing R] [Fintype b] [Fintype a]
  [DecidableEq b] [DecidableEq a]

/-- The determinant of `s` completed by the last rows of `k⁻¹`, multiplied by `det k`,
is the determinant of `s` paired with the first columns of `k`. -/
theorem det_fromRows_toRows₂_inv_mul_det (s : Matrix b (b ⊕ a) R)
    (k : GeneralLinearGroup (b ⊕ a) R) :
    (fromRows s ((↑k⁻¹ : Matrix (b ⊕ a) (b ⊕ a) R).toRows₂)).det *
      (k : Matrix (b ⊕ a) (b ⊕ a) R).det =
      (s * (k : Matrix (b ⊕ a) (b ⊕ a) R).toCols₁).det := by
  have hbottom : (↑k⁻¹ : Matrix (b ⊕ a) (b ⊕ a) R).toRows₂ *
      (k : Matrix (b ⊕ a) (b ⊕ a) R) =
      (1 : Matrix (b ⊕ a) (b ⊕ a) R).toRows₂ := by
    ext i j
    simpa [Matrix.mul_apply] using congrArg
      (fun M : Matrix (b ⊕ a) (b ⊕ a) R ↦ M (Sum.inr i) j) (Units.inv_mul k)
  have hblocks : fromRows s ((↑k⁻¹ : Matrix (b ⊕ a) (b ⊕ a) R).toRows₂) *
      (k : Matrix (b ⊕ a) (b ⊕ a) R) = fromBlocks
        (s * (k : Matrix (b ⊕ a) (b ⊕ a) R).toCols₁)
        (s * (k : Matrix (b ⊕ a) (b ⊕ a) R).toCols₂) 0 1 := by
    rw [fromRows_mul, hbottom]
    ext (i | i) (j | j) <;> simp [Matrix.mul_apply, Matrix.one_apply]
  simpa only [det_mul, det_fromBlocks_zero₂₁, det_one, mul_one] using congrArg det hblocks

/-- **Complementary minors of an invertible matrix.** The upper left block of `g` has determinant
`det g` times the determinant of the lower right block of `g⁻¹`. -/
theorem GeneralLinearGroup.det_toBlocks₁₁ (g : GL (b ⊕ a) R) :
    g.val.toBlocks₁₁.det = g⁻¹.val.toBlocks₂₂.det * g.val.det := by
  have h := det_submatrix_inr_eq_sign_mul_det_mul_det_submatrix_inl _ _ (Units.inv_mul g) 1 1
  simp only [Equiv.Perm.sign_one, Equiv.Perm.coe_one, Function.id_comp, Units.val_one,
    Int.cast_one, one_mul] at h
  rw [toBlocks₁₁_eq_submatrix, toBlocks₂₂_eq_submatrix, h, mul_right_comm, ← det_mul,
    Units.inv_mul, det_one, one_mul]

end Matrix
