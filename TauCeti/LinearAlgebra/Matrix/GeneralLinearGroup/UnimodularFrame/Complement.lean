/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import TauCeti.Data.Matrix.ColumnRowPartitioned
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary

/-!
# Complementary frames of invertible matrices

Two invertible matrices with the same last rows of their inverses have first columns
related by an invertible change of basis. Its determinant is the factor relating the
original determinants. This is the fiber comparison needed to descend determinant-weighted
column data to complementary row data.
-/

public section

open scoped MatrixGroups

namespace Matrix.GeneralLinearGroup

/-- Equality of the last rows of two inverse matrices gives a change of basis between the
first columns. The determinant of that change of basis accounts for the entire change in
determinant between the two matrices. -/
theorem exists_toCols₁_eq_mul_and_det_eq_of_toRows₂_inv_eq {R b a : Type*} [CommRing R]
    [Fintype b] [Fintype a] [DecidableEq b] [DecidableEq a] (k l : GL (b ⊕ a) R)
    (h : (k⁻¹ : GL (b ⊕ a) R).val.toRows₂ = (l⁻¹ : GL (b ⊕ a) R).val.toRows₂) :
    ∃ u : GL b R, l.val.toCols₁ = k.val.toCols₁ * u.val ∧ l.val.det = k.val.det * u.val.det := by
  let g := k⁻¹ * l
  have hg : k * g = l := by simp [g, ← mul_assoc]
  have hrows : g.val.toRows₂ = (1 : Matrix (b ⊕ a) (b ⊕ a) R).toRows₂ := by
    dsimp only [g]
    rw [coe_mul, toRows₂_mul, h, ← toRows₂_mul, ← coe_mul, inv_mul_cancel, coe_one]
  have h₂₁ : g.val.toBlocks₂₁ = 0 := by
    ext i j
    simpa [toBlocks₂₁, submatrix_apply] using congrFun (congrFun hrows i) (Sum.inl j)
  have h₂₂ : g.val.toBlocks₂₂ = 1 := by
    ext i j
    simpa [toBlocks₂₂, submatrix_apply, Matrix.one_apply] using
      congrFun (congrFun hrows i) (Sum.inr j)
  let u := g.toBlocks₁₁GL h₂₁ h₂₂
  have hgblock : g.val = fromBlocks u.val g.val.toBlocks₁₂ 0 1 := by
    rw [← h₂₁, ← h₂₂, coe_toBlocks₁₁GL, fromBlocks_toBlocks]
  refine ⟨u, ?_, ?_⟩
  · rw [← hg, coe_mul, hgblock, toCols₁_mul_fromBlocks_zero₂₁]
  · rw [← hg, coe_mul, det_mul, hgblock, det_fromBlocks_zero₂₁, det_one, mul_one]

end Matrix.GeneralLinearGroup
