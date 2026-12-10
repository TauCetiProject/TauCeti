/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Basic
import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Witt.Basic

/-!
# Witt extension in matrix coordinates

Two matrices with independent columns and the same Gram matrix for a nondegenerate
Hermitian form are related by left multiplication by a unitary matrix. This is the
coordinate form of `TauCeti.SignedHermitianSpace.exists_mem_quasiReflectionSubgroup_apply_eq`
(Scharlau, *Quadratic and Hermitian Forms*, Chapter 7).
-/

public section

open TauCeti

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Two independent column families with the same Hermitian Gram matrix differ by an
ambient isometry. The Gram matrix of the family itself may be singular. -/
theorem exists_unitaryGroupOf_mul_eq_of_gram_eq {K ι : Type*} [Field K] [StarRing K]
    {J : Matrix n n K} (hJ : J.IsHermitian) (hu : IsUnit J) (hstar : ∃ z : K, star z ≠ z)
    {A B : Matrix n ι K} (hA : LinearIndependent K A.col) (hB : LinearIndependent K B.col)
    (hAB : Aᴴ * J * A = Bᴴ * J * B) :
    ∃ g : unitaryGroupOf J, (g.val : Matrix n n K) * A = B := by
  let : Finite ι := hA.finite
  let hreg := hu.isRegular.right
  let H := hJ.signedHermitianSpace hreg
  have hpair (i j : ι) : H.form (A.col i) (A.col j) = H.form (B.col i) (B.col j) := by
    simp only [Matrix.mul_assoc] at hAB
    simpa only [H, hJ.signedHermitianSpace_form, Matrix.mul_apply,
      conjTranspose_apply, col_apply, dotProduct, mulVec, Pi.star_apply] using
      congr_fun (congr_fun hAB i) j
  obtain ⟨e, he, heAB⟩ := H.exists_mem_quasiReflectionSubgroup_apply_eq hstar hA hB hpair
  let g := GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv e)
  have hg (x : n → K) : (g : Matrix n n K) *ᵥ x = e x := by
    have h := GeneralLinearGroup.toLin.apply_symm_apply
      (LinearMap.GeneralLinearGroup.ofLinearEquiv e)
    exact LinearMap.congr_fun (congrArg Units.val h) x
  refine ⟨⟨g, mem_unitaryGroupOf_iff_forall_dotProduct.2 fun x y ↦ ?_⟩, ?_⟩
  · rw [hg, hg, ← hJ.signedHermitianSpace_form hreg, ← hJ.signedHermitianSpace_form hreg]
    exact LinearMap.mem_isometryGroup_iff.1 (H.quasiReflectionSubgroup_le_isometryGroup he) x y
  · ext i j
    exact congr_fun ((hg (A.col j)).trans (heAB j)) i

end Matrix
