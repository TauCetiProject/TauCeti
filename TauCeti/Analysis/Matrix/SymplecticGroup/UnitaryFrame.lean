/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TotallyReal.Lagrangian
public import TauCeti.LinearAlgebra.TotallyReal.RealCoord

/-!
# Unitary frames of images of Lagrangians under symplectic matrices

A real symplectic matrix `Ψ` acts on `ℂⁿ` in the real coordinates `(Re z, Im z)`
(`Matrix.realCoordLin`), and maps the Lagrangian `U ℝⁿ` framed by a unitary matrix `U` to a
Lagrangian with the invertible frame `Matrix.realCoordMul Ψ U` (`Matrix.det_realCoordMul_ne_zero`).
Its real orthonormalization is a unitary frame of the image
(`TauCeti.GLSymplectic.imageUnitaryFrame`), continuous in `Ψ` and `U`
(`TauCeti.GLSymplectic.continuous_imageUnitaryFrame`). A symplectic matrix is a linear
isomorphism, so it keeps the dimension of the intersection of two Lagrangians
(`TauCeti.GLSymplectic.finrank_realImage_imageUnitaryFrame_inf`).

## Main declarations

* `TauCeti.GLSymplectic.imageUnitaryFrame`: a unitary frame of the image of a Lagrangian under a
  symplectic matrix.
* `TauCeti.GLSymplectic.realImage_imageUnitaryFrame`: it frames the image.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Section 2.3 (the action of the symplectic group on the Lagrangian
  Grassmannian).
-/

public section

noncomputable section

open Module Matrix Matrix.GeneralLinearGroup
open scoped Matrix

namespace TauCeti.GLSymplectic

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The invertible frame `Matrix.realCoordMul Ψ U` of `Ψ (U ℝⁿ)`. -/
private def realCoordMulUnit (Ψ : GLSymplectic n ℝ) (U : unitaryGroup n ℂ) : GL n ℂ :=
  ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2
    (det_realCoordMul_ne_zero (mem_iff_mem_symplecticGroup.1 Ψ.property) (Unitary.toUnits U).isUnit
      (map_im_conjTranspose_mul_self_of_mem_unitaryGroup U.property)))).unit

private theorem coe_realCoordMulUnit (Ψ : GLSymplectic n ℝ) (U : unitaryGroup n ℂ) :
    (realCoordMulUnit Ψ U : Matrix n n ℂ) =
      realCoordMul ((Ψ : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) U :=
  IsUnit.unit_spec _

/-- **A unitary frame of the image of a Lagrangian under a symplectic matrix.** The image
`Ψ (U ℝⁿ)` of the Lagrangian `U ℝⁿ` under a symplectic matrix `Ψ`, acting on `ℂⁿ` in real
coordinates (`Matrix.realCoordLin`), is again Lagrangian; this is the real orthonormalization of
its frame `Matrix.realCoordMul Ψ U`, which is unitary. -/
def imageUnitaryFrame (Ψ : GLSymplectic n ℝ) (U : unitaryGroup n ℂ) : unitaryGroup n ℂ :=
  ⟨realOrthonormalize (realCoordMulUnit Ψ U), realOrthonormalize_mem_unitaryGroup (by
    rw [coe_realCoordMulUnit,
      map_im_conjTranspose_mul_self_realCoordMul (mem_iff_mem_symplecticGroup.1 Ψ.property),
      map_im_conjTranspose_mul_self_of_mem_unitaryGroup U.property])⟩

/-- `TauCeti.GLSymplectic.imageUnitaryFrame Ψ U` frames the image of `U ℝⁿ` under `Ψ`. -/
theorem realImage_imageUnitaryFrame (Ψ : GLSymplectic n ℝ) (U : unitaryGroup n ℂ) :
    (imageUnitaryFrame Ψ U : Matrix n n ℂ).realImage =
      (U : Matrix n n ℂ).realImage.map
        (realCoordLin ((Ψ : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ)) := by
  rw [imageUnitaryFrame, Subtype.coe_mk, realImage_realOrthonormalize, coe_realCoordMulUnit,
    realImage_realCoordMul]

/-- The identity moves no frame. -/
@[simp]
theorem imageUnitaryFrame_one (U : unitaryGroup n ℂ) : imageUnitaryFrame 1 U = U := by
  have h : (realCoordMulUnit 1 U : Matrix n n ℂ) = U := by simp [coe_realCoordMulUnit]
  refine Subtype.ext ?_
  rw [imageUnitaryFrame, Subtype.coe_mk,
    coe_realOrthonormalize_of_map_re_conjTranspose_mul_self_eq_one, h]
  rw [h, map_re_conjTranspose_mul_self_of_mem_unitaryGroup U.property]

open scoped Matrix.Norms.L2Operator in
theorem continuous_imageUnitaryFrame :
    Continuous fun p : GLSymplectic n ℝ × unitaryGroup n ℂ ↦ imageUnitaryFrame p.1 p.2 := by
  have hP : Continuous fun p : GLSymplectic n ℝ × unitaryGroup n ℂ ↦
      ((p.1 : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) :=
    Units.continuous_val.comp (continuous_subtypeVal.comp continuous_fst)
  have hU : Continuous fun p : GLSymplectic n ℝ × unitaryGroup n ℂ ↦ (p.2 : Matrix n n ℂ) :=
    continuous_subtypeVal.comp continuous_snd
  have hM : Continuous fun p : GLSymplectic n ℝ × unitaryGroup n ℂ ↦
      realCoordMul ((p.1 : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) p.2 :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ ((continuous_apply i).comp
      ((complexToRealPi n).symm.continuous.comp (hP.matrix_mulVec
        ((complexToRealPi n).continuous.comp (continuous_pi fun k ↦ hU.matrix_elem k j))))).congr
      fun p ↦ (realCoordMul_apply _ _ i j).symm
  have hM' : Continuous fun p : GLSymplectic n ℝ × unitaryGroup n ℂ ↦ realCoordMulUnit p.1 p.2 :=
    (Units.isOpenEmbedding_val (R := Matrix n n ℂ)).continuous_iff.2
      (hM.congr fun p ↦ (coe_realCoordMulUnit p.1 p.2).symm)
  exact (Units.continuous_val.comp (continuous_realOrthonormalize hM')).subtype_mk _

/-- A symplectic matrix carries the intersection of two Lagrangians onto the intersection of
their images, so the two intersections have the same dimension. -/
theorem finrank_realImage_imageUnitaryFrame_inf (Ψ : GLSymplectic n ℝ)
    (U V : unitaryGroup n ℂ) :
    finrank ℝ ((imageUnitaryFrame Ψ U : Matrix n n ℂ).realImage ⊓
        (imageUnitaryFrame Ψ V : Matrix n n ℂ).realImage : Submodule ℝ (EuclideanSpace ℂ n)) =
      finrank ℝ ((U : Matrix n n ℂ).realImage ⊓ (V : Matrix n n ℂ).realImage :
        Submodule ℝ (EuclideanSpace ℂ n)) := by
  have hinj := realCoordLin_injective (Units.isUnit (Ψ : GL (n ⊕ n) ℝ))
  rw [realImage_imageUnitaryFrame, realImage_imageUnitaryFrame, ← Submodule.map_inf _ hinj]
  exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq.symm

end TauCeti.GLSymplectic
