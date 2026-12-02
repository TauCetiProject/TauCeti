/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary

/-!
# Complementary blocks of invertible matrices

Fixing the last rows of the inverse fixes the span of the first columns. The transition
matrix on those columns accounts for the entire change in the determinant. This is the
fiber calculation behind determinant-weighted matching of functions on complementary frames.
-/

public section

namespace Matrix.GeneralLinearGroup

variable {R b a : Type*} [CommRing R] [Fintype b] [Fintype a]
  [DecidableEq b] [DecidableEq a]

/-- If two invertible matrices have the same last rows in their inverses, their first
columns differ by an invertible change of basis whose determinant is the ratio of their
determinants. -/
theorem exists_toCols₁_eq_mul_of_toRows₂_inv_eq (k l : GL (b ⊕ a) R)
    (h : (↑k⁻¹ : Matrix (b ⊕ a) (b ⊕ a) R).toRows₂ =
      (↑l⁻¹ : Matrix (b ⊕ a) (b ⊕ a) R).toRows₂) :
    ∃ t : GL b R, (l : Matrix (b ⊕ a) (b ⊕ a) R).toCols₁ =
        (k : Matrix (b ⊕ a) (b ⊕ a) R).toCols₁ * (t : Matrix b b R) ∧
      (l : Matrix (b ⊕ a) (b ⊕ a) R).det = (k : Matrix (b ⊕ a) (b ⊕ a) R).det *
        (t : Matrix b b R).det := by
  let g := k⁻¹ * l
  have hrows : (g : Matrix (b ⊕ a) (b ⊕ a) R).toRows₂ =
      (1 : Matrix (b ⊕ a) (b ⊕ a) R).toRows₂ := by
    have hl : (↑l⁻¹ : Matrix (b ⊕ a) (b ⊕ a) R) * (l : Matrix (b ⊕ a) (b ⊕ a) R) = 1 :=
      Units.inv_mul l
    ext i j
    calc
      (g : Matrix (b ⊕ a) (b ⊕ a) R).toRows₂ i j =
          ((↑k⁻¹ : Matrix (b ⊕ a) (b ⊕ a) R).toRows₂ * (l : Matrix (b ⊕ a) (b ⊕ a) R)) i j := by
        simp [g, Matrix.mul_apply]
      _ = (1 : Matrix (b ⊕ a) (b ⊕ a) R).toRows₂ i j := by
        rw [h]
        simpa only [toRows₂_apply, Matrix.mul_apply] using
          congrArg (fun M : Matrix (b ⊕ a) (b ⊕ a) R ↦ M (Sum.inr i) j) hl
  have h₂₁ : (g : Matrix (b ⊕ a) (b ⊕ a) R).toBlocks₂₁ = 0 := by
    ext i j
    simpa [toBlocks₂₁, Matrix.one_apply] using congr_fun (congr_fun hrows i) (Sum.inl j)
  have h₂₂ : (g : Matrix (b ⊕ a) (b ⊕ a) R).toBlocks₂₂ = 1 := by
    ext i j
    simpa [toBlocks₂₂, Matrix.one_apply] using congr_fun (congr_fun hrows i) (Sum.inr j)
  let t := g.toBlocks₁₁GL h₂₁ h₂₂
  have hg : (g : Matrix (b ⊕ a) (b ⊕ a) R) =
      fromBlocks (↑t : Matrix b b R) (g : Matrix (b ⊕ a) (b ⊕ a) R).toBlocks₁₂ 0 1 := by
    dsimp only [t]
    rw [coe_toBlocks₁₁GL, ← h₂₁, ← h₂₂, fromBlocks_toBlocks]
  have hl : (l : Matrix (b ⊕ a) (b ⊕ a) R) =
      (k : Matrix (b ⊕ a) (b ⊕ a) R) * (g : Matrix (b ⊕ a) (b ⊕ a) R) := by
    simp [g]
  refine ⟨t, ?_, ?_⟩
  · conv_lhs => rw [hl, hg]
    ext i j
    simp [Matrix.mul_apply, Fintype.sum_sum_type]
  · conv_lhs => rw [hl, det_mul, hg]
    simp [det_fromBlocks_zero₂₁]

end Matrix.GeneralLinearGroup
