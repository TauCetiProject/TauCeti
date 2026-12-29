/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.Matrix.SesquilinearForm

/-!
# Inverse Gram matrices

If `G` is the Gram matrix of a nondegenerate bilinear form in a basis, then `(G⁻¹)ᵀ` is the Gram
matrix of the dual form in the dual basis. This file shows that the dual form of an alternating form
is alternating, for matrices over a commutative ring. The same holds for `G⁻¹`, which is then
`-(G⁻¹)ᵀ`.

More generally, let `C` be an invertible matrix. Then its form is nondegenerate, and it is
`ε`-symmetric, that is `Cᵀ = ε C`, exactly when the form of `C⁻¹` is.

## Main results

* `Matrix.isAlt_toBilin'_inv_transpose`: the inverse transpose of an alternating Gram matrix is
  alternating.
* `Matrix.transpose_inv_eq_smul_iff`: an invertible matrix satisfies `Cᵀ = ε C` exactly when its
  inverse does.
* `Matrix.forall_toBilin'_apply_eq_mul_iff`: the form of `D` is `ε`-symmetric exactly when
  `Dᵀ = ε D`.
* `Matrix.nondegenerate_toBilin'_of_isUnit`: the form of an invertible matrix is nondegenerate.
* `Matrix.isAlt_toBilin'_inv_iff`: an invertible matrix is alternating exactly when its inverse is.
-/

public section

namespace Matrix

/-- The dual form of an alternating form is alternating, on Gram matrices. For a singular `G` the
inverse is zero by convention. -/
theorem isAlt_toBilin'_inv_transpose {I R : Type*} [CommRing R] [DecidableEq I] [Fintype I]
    {G : Matrix I I R} (h : G.toBilin'.IsAlt) : G⁻¹ᵀ.toBilin'.IsAlt := by
  by_cases hG : IsUnit G.det
  · have h' := isAlt_toBilin'_transpose_mul_mul h G⁻¹
    rwa [Matrix.mul_assoc, mul_nonsing_inv G hG, Matrix.mul_one] at h'
  · simp [nonsing_inv_apply_not_isUnit G hG, LinearMap.BilinForm.isAlt_zero]

/-- An invertible matrix `C` satisfies `Cᵀ = ε C` exactly when its inverse does. For `ε = 1` and
`ε = -1` these are the symmetric and the skew-symmetric matrices. -/
theorem transpose_inv_eq_smul_iff {I R : Type*} [CommRing R] [DecidableEq I] [Fintype I]
    {C : Matrix I I R} (hC : IsUnit C) {ε : R} : C⁻¹ᵀ = ε • C⁻¹ ↔ Cᵀ = ε • C := by
  have key {D : Matrix I I R} (hD : IsUnit D) (h : Dᵀ = ε • D) : D⁻¹ᵀ = ε • D⁻¹ := by
    have hdet := (isUnit_iff_isUnit_det D).mp hD
    have h1 : ε • D⁻¹ᵀ * D = 1 := by
      rw [Matrix.smul_mul, ← Matrix.mul_smul, ← h, ← transpose_mul, mul_nonsing_inv _ hdet,
        transpose_one]
    simpa using congrArg transpose (inv_eq_left_inv h1)
  refine ⟨fun h ↦ ?_, key hC⟩
  simpa [nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det C).mp hC)] using
    key (isUnit_nonsing_inv_iff.mpr hC) h

/-- The bilinear form with matrix `D` satisfies `B y x = ε * B x y` exactly when `Dᵀ = ε D`. -/
theorem forall_toBilin'_apply_eq_mul_iff {I R : Type*} [CommRing R] [DecidableEq I] [Fintype I]
    {D : Matrix I I R} {ε : R} :
    (∀ x y, toBilin' D y x = ε * toBilin' D x y) ↔ Dᵀ = ε • D := by
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ by simpa using h (Pi.single i 1) (Pi.single j 1),
    fun h x y ↦ ?_⟩
  simpa [toBilin'_apply'] using
    apply_comp_dotProduct_mulVec (σ := RingHom.id R) (fun _ ↦ rfl) (by simpa using h) y x

/-- The bilinear form of an invertible matrix is nondegenerate, over every commutative ring. -/
theorem nondegenerate_toBilin'_of_isUnit {I R : Type*} [CommRing R] [DecidableEq I] [Fintype I]
    {D : Matrix I I R} (hD : IsUnit D) :
    (toBilin' D).Nondegenerate :=
  (Nondegenerate.of_det_mem_nonZeroDivisors
    ((isUnit_iff_isUnit_det D).mp hD).mem_nonZeroDivisors).toBilin'

/-- The bilinear form of an invertible matrix is alternating exactly when that of its inverse is. -/
theorem isAlt_toBilin'_inv_iff {I R : Type*} [CommRing R] [DecidableEq I] [Fintype I]
    {G : Matrix I I R} (hG : IsUnit G) : G⁻¹.toBilin'.IsAlt ↔ G.toBilin'.IsAlt := by
  have key {D : Matrix I I R} (h : D.toBilin'.IsAlt) : D⁻¹.toBilin'.IsAlt := by
    have h' := isAlt_toBilin'_inv_transpose h
    rw [← transpose_transpose D⁻¹, transpose_eq_neg_of_isAlt_toBilin' h', map_neg]
    exact LinearMap.BilinForm.isAlt_neg.mpr h'
  refine ⟨fun h ↦ ?_, key⟩
  simpa [nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det G).mp hG)] using key h

end Matrix
