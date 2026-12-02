/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.LinearAlgebra.Matrix.Determinant.ComplementaryMinor

/-!
# Jacobi's complementary-minor identity with an added block

A bordered Gram determinant involves a principal minor of an ambient Gram matrix together
with the pairings against additional columns. If the Gram matrix of those columns is shifted
by an invertible block, the complementary minor acquires an explicit correction term.
The bordered determinant itself need not be invertible.

This is the matrix calculation for the added block in `New.Filling.jacobi_perp_discriminant`
in `Lib/General/NumberTheory/LatticeCovolumes.lean` of lsernau/grh-lean (commit `72fead1`).
It uses Jacobi's complementary-minor identity and block inversion by the Schur complement.
-/

public section

namespace Matrix

variable {m n k R : Type*} [CommRing R] [Fintype m] [Fintype n] [Fintype k]
  [DecidableEq m] [DecidableEq n] [DecidableEq k]

/-- In the block matrix with rows `[A, A * X]` and `[Y * A, D + Y * A * X]`, retain
all of the border indices and the first part of the indices of `A`. The determinant of this
minor is `det A * det D` times the complementary minor of `A⁻¹ + X * D⁻¹ * Y`.
Only `A` and `D` need to be invertible. -/
theorem det_bordered_complementary_minor (A : Matrix (m ⊕ n) (m ⊕ n) R)
    (D : Matrix k k R) (X : Matrix (m ⊕ n) k R) (Y : Matrix k (m ⊕ n) R)
    (hA : IsUnit A.det) (hD : IsUnit D.det) :
    (fromBlocks A.toBlocks₁₁ ((A * X).submatrix Sum.inl id)
      ((Y * A).submatrix id Sum.inl) (D + Y * A * X)).det =
      A.det * D.det * ((A⁻¹ + X * D⁻¹ * Y).toBlocks₂₂).det := by
  let : Invertible A := invertibleOfIsUnitDet A hA
  have hSchur : (D + Y * A * X) - Y * A * ⅟A * (A * X) = D := by
    simp [Matrix.mul_assoc]
  let : Invertible ((D + Y * A * X) - Y * A * ⅟A * (A * X)) :=
    invertibleOfIsUnitDet _ (hSchur.symm ▸ hD)
  let B := fromBlocks A (A * X) (Y * A) (D + Y * A * X)
  let : Invertible B := fromBlocks₁₁Invertible _ _ _ _
  have hdet : B.det = A.det * D.det := by
    simp only [B, det_fromBlocks₁₁, hSchur]
  have hSchurInv := (invOf_eq_nonsing_inv _).trans (congrArg (·⁻¹) hSchur)
  have hInv : (⅟B).toBlocks₁₁ = A⁻¹ + X * D⁻¹ * Y := by
    simp only [B, invOf_fromBlocks₁₁_eq, toBlocks_fromBlocks₁₁, hSchurInv]
    -- Cancel the factors of `A` before converting the remaining `⅟A` to `A⁻¹`.
    simp [-invOf_eq_nonsing_inv, ← Matrix.mul_assoc]
    simp
  let e : n ⊕ (m ⊕ k) ≃ (m ⊕ n) ⊕ k :=
    (Equiv.sumAssoc n m k).symm.trans (Equiv.sumCongr (Equiv.sumComm n m) (Equiv.refl k))
  have hinr : (e ∘ Sum.inr) = Sum.map (Sum.inl : m → m ⊕ n) (id : k → k) := by
    funext i
    cases i <;> simp [e]
  have hinl : (e ∘ Sum.inl) = Sum.inl ∘ Sum.inr := by
    funext i
    simp [e]
  have hkeep : B.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr) =
      fromBlocks A.toBlocks₁₁ ((A * X).submatrix Sum.inl id)
        ((Y * A).submatrix id Sum.inl) (D + Y * A * X) := by
    have h₁₁ : A.submatrix Sum.inl Sum.inl = A.toBlocks₁₁ := by
      ext i j
      simp [toBlocks₁₁]
    simp [B, hinr, h₁₁]
  have hdrop : (⅟B).submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) =
      ((⅟B).toBlocks₁₁).toBlocks₂₂ := by
    ext i j
    simp [hinl, toBlocks₁₁, toBlocks₂₂]
  simpa [-invOf_eq_nonsing_inv, hkeep, hdrop, hdet, hInv] using
    det_submatrix_comp_inr_eq_sign_mul_det_mul_det_submatrix_comp_inl
      B (⅟B) (mul_invOf_self B) e 1 1

end Matrix
