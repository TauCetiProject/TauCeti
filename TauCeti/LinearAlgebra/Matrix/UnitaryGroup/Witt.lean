/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form
import TauCeti.LinearAlgebra.Matrix.DotProduct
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
  have hSep : J.SeparatingLeft := separatingLeft_iff_vecMul_injective.2 <|
    isRightRegular_iff_vecMul_injective.1 hu.isRegular.right
  let H := SignedHermitianSpace.ofMatrix J hJ hSep
  have hpair (i j : ι) : H.form (A.col i) (A.col j) = H.form (B.col i) (B.col j) := by
    simpa only [H, SignedHermitianSpace.ofMatrix_form_apply, conjTranspose_mul_mul_apply] using
      congr_fun₂ hAB i j
  obtain ⟨e, he, heAB⟩ := H.exists_mem_quasiReflectionSubgroup_apply_eq hstar hA hB hpair
  let g := GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv e)
  have hg (x : n → K) : (g : Matrix n n K) *ᵥ x = e x := by
    rw [← mulVecLin_apply, ← GeneralLinearGroup.toLin_apply]
    simpa only [g, MulEquiv.apply_symm_apply] using
      congrFun (LinearMap.GeneralLinearGroup.coe_ofLinearEquiv e) x
  refine ⟨⟨g, mem_unitaryGroupOf_iff_forall_dotProduct.2 fun x y ↦ ?_⟩, ?_⟩
  · rw [hg, hg, ← SignedHermitianSpace.ofMatrix_form_apply J hJ hSep,
      ← SignedHermitianSpace.ofMatrix_form_apply J hJ hSep]
    exact LinearMap.mem_isometryGroup_iff.1 (H.quasiReflectionSubgroup_le_isometryGroup he) x y
  · ext i j
    rw [← col_apply ((g : Matrix n n K) * A), col_mul_eq_mulVec_col, hg, heAB, col_apply]

end Matrix
