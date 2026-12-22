/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TotallyReal.Lagrangian
public import TauCeti.LinearAlgebra.TotallyReal.RealCoord
public import TauCeti.Topology.Algebra.SymplecticGroup
import TauCeti.Geometry.Symplectic.WittExtension
import TauCeti.LinearAlgebra.Dimension.Intersection
import TauCeti.Topology.Algebra.Module.FiniteDimension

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

Every real-linear symplectomorphism of `ℂⁿ` for `Im ⟪·, ·⟫` acts in real coordinates by a
symplectic matrix (`Matrix.exists_realCoordLin_eq_of_isSymplectomorphism`), and a continuous
family of them by a continuous family of symplectic matrices
(`Matrix.exists_continuous_realCoordLin_eq`); conversely a continuous family of symplectic
matrices acts by a continuous family of such maps (`TauCeti.GLSymplectic.realCoordCLM`,
`TauCeti.GLSymplectic.continuous_realCoordCLM`). By the
linear Darboux theorem some symplectomorphism carries the Lagrangian `ℝⁿ`
(`TauCeti.isLagrangian_realSubspace`) onto any given Lagrangian `L`, so moving the identity frame
of `ℝⁿ` by its matrix gives a unitary frame of `L`: every Lagrangian subspace of `ℂⁿ` is `U ℝⁿ` for
a unitary matrix `U` (`Matrix.UnitaryGroup.exists_realImage_eq_of_isLagrangian`).

## Main declarations

* `TauCeti.GLSymplectic.imageUnitaryFrame`: a unitary frame of the image of a Lagrangian under a
  symplectic matrix.
* `TauCeti.GLSymplectic.realImage_imageUnitaryFrame`: it frames the image.
* `TauCeti.GLSymplectic.realCoordCLM`: a symplectic matrix acting on `ℂⁿ` in real coordinates, as
  a continuous linear map preserving `Im ⟪·, ·⟫`, continuous in the matrix.
* `Matrix.exists_continuous_realCoordLin_eq`: continuous families of linear symplectic maps of
  `ℂⁿ` are continuous families of symplectic matrices.
* `Matrix.UnitaryGroup.exists_realImage_eq_of_isLagrangian`: Lagrangian subspaces of `ℂⁿ` have
  unitary frames.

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
@[simp]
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
    hP.matrix_realCoordMul hU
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
  rw [realImage_imageUnitaryFrame, realImage_imageUnitaryFrame]
  exact Submodule.finrank_map_inf_map_of_injective
    (realCoordLin_injective (Units.isUnit (Ψ : GL (n ⊕ n) ℝ))) _ _

/-- The real-linear map `Matrix.realCoordLin M` of `ℂⁿ` of a symplectic matrix `M`, acting in the
real coordinates `(Re z, Im z)`, as a continuous linear map. -/
def realCoordCLM (M : GLSymplectic n ℝ) : EuclideanSpace ℂ n →L[ℝ] EuclideanSpace ℂ n :=
  LinearMap.toContinuousLinearMap (realCoordLin ((M : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ))

@[simp]
theorem realCoordCLM_apply (M : GLSymplectic n ℝ) (v : EuclideanSpace ℂ n) :
    realCoordCLM M v = realCoordLin ((M : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) v :=
  (rfl)

/-- The maps `TauCeti.GLSymplectic.realCoordCLM M` depend continuously on the symplectic matrix
`M`. Together with `TauCeti.GLSymplectic.imInnerSymplecticForm_realCoordCLM_realCoordCLM`, this is
the converse of `Matrix.exists_continuous_realCoordLin_eq`. -/
theorem continuous_realCoordCLM : Continuous (realCoordCLM (n := n)) := by
  refine continuous_clm_apply.2 fun v ↦ ?_
  simp only [realCoordCLM_apply, realCoordLin_apply]
  fun_prop

/-- A symplectic matrix, acting on `ℂⁿ` in real coordinates, preserves `Im ⟪·, ·⟫`. -/
theorem imInnerSymplecticForm_realCoordCLM_realCoordCLM (M : GLSymplectic n ℝ)
    (u v : EuclideanSpace ℂ n) :
    imInnerSymplecticForm _ (realCoordCLM M u) (realCoordCLM M v) =
      imInnerSymplecticForm _ u v :=
  BilinForm.isIsometry_iff.1
    (isIsometry_realCoordLin (mem_iff_mem_symplecticGroup.1 M.property)) u v

@[simp]
theorem realCoordCLM_one : realCoordCLM (1 : GLSymplectic n ℝ) = 1 := by
  ext v
  simp

@[simp]
theorem realCoordCLM_mul (M N : GLSymplectic n ℝ) :
    realCoordCLM (M * N) = realCoordCLM M * realCoordCLM N := by
  ext v
  simp [realCoordLin_mul]

end TauCeti.GLSymplectic

namespace Matrix

open TauCeti TauCeti.SymplecticForm

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A linear symplectomorphism of `ℂⁿ` for `Im ⟪·, ·⟫` is `Matrix.realCoordLin P` for a
symplectic matrix `P`, read in the symplectic subgroup of the general linear group. -/
theorem exists_realCoordLin_eq_of_isSymplectomorphism
    {g : EuclideanSpace ℂ n ≃ₗ[ℝ] EuclideanSpace ℂ n}
    (hg : IsSymplectomorphism (imInnerSymplecticForm _) (imInnerSymplecticForm _) g) :
    ∃ P : GLSymplectic n ℝ,
      realCoordLin ((P : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) = g := by
  set Q := LinearMap.toMatrix
    ((EuclideanSpace.basisFun n ℂ).imInnerSymplecticBasis.reindex (Equiv.sumComm n n))
    ((EuclideanSpace.basisFun n ℂ).imInnerSymplecticBasis.reindex (Equiv.sumComm n n))
    (g : EuclideanSpace ℂ n →ₗ[ℝ] EuclideanSpace ℂ n)
  have hQ : Q ∈ symplecticGroup n ℝ :=
    toMatrix_mem_symplecticGroup_iff_isIsometry.2 (BilinForm.isIsometry_iff.2 hg.apply)
  exact ⟨⟨GLSymplectic.ofSymplecticGroup n ℝ ⟨Q, hQ⟩, GLSymplectic.ofSymplecticGroup_mem _ _ _⟩,
    by simp [Q]⟩

/-- A continuous family of real-linear maps of `ℂⁿ` preserving `Im ⟪·, ·⟫`, over any parameter
space, is `Matrix.realCoordLin` of a continuous family of symplectic matrices: their matrices in
the real coordinates `(Re z, Im z)`. -/
theorem exists_continuous_realCoordLin_eq {X : Type*} [TopologicalSpace X]
    {Φ : X → EuclideanSpace ℂ n →L[ℝ] EuclideanSpace ℂ n} (hc : Continuous Φ)
    (hΦ : ∀ x u v, imInnerSymplecticForm _ (Φ x u) (Φ x v) = imInnerSymplecticForm _ u v) :
    ∃ P : C(X, GLSymplectic n ℝ), ∀ x,
      realCoordLin ((P x : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) = Φ x := by
  let B := (EuclideanSpace.basisFun n ℂ).imInnerSymplecticBasis.reindex (Equiv.sumComm n n)
  have hsymp (x : X) : ContinuousLinearMap.toMatrixCLM B (Φ x) ∈ symplecticGroup n ℝ := by
    rw [ContinuousLinearMap.toMatrixCLM_apply]
    exact toMatrix_mem_symplecticGroup_iff_isIsometry.2 (BilinForm.isIsometry_iff.2 (hΦ x))
  refine ⟨⟨fun x ↦ GLSymplectic.symplecticGroupContinuousMulEquiv n ℝ ⟨_, hsymp x⟩,
    (GLSymplectic.symplecticGroupContinuousMulEquiv n ℝ).continuous.comp
      (((ContinuousLinearMap.toMatrixCLM B).continuous.comp hc).subtype_mk _)⟩, fun x ↦ ?_⟩
  simp only [ContinuousMap.coe_mk, GLSymplectic.coe_symplecticGroupContinuousMulEquiv,
    GLSymplectic.coe_ofSymplecticGroup, ContinuousLinearMap.toMatrixCLM_apply]
  exact realCoordLin_toMatrix _

namespace UnitaryGroup

/-- **Lagrangian subspaces of `ℂⁿ` have unitary frames.** Every Lagrangian subspace of `ℂⁿ`, for
the form `Im ⟪·, ·⟫`, is the image `U ℝⁿ` of `ℝⁿ` under a unitary matrix `U`. -/
theorem exists_realImage_eq_of_isLagrangian {L : Submodule ℝ (EuclideanSpace ℂ n)}
    (hL : (imInnerSymplecticForm (EuclideanSpace ℂ n)).IsLagrangian L) :
    ∃ U : unitaryGroup n ℂ, (U : Matrix n n ℂ).realImage = L := by
  -- A symplectomorphism carrying `ℝⁿ` onto `L` acts by a symplectic matrix `P`, and the image of
  -- the identity frame under `P` frames `L`.
  obtain ⟨g, hg, hgL⟩ := exists_isSymplectomorphism_map_eq _ _ rfl isLagrangian_realSubspace hL
  obtain ⟨P, hP⟩ := exists_realCoordLin_eq_of_isSymplectomorphism hg
  refine ⟨GLSymplectic.imageUnitaryFrame P 1, ?_⟩
  rw [GLSymplectic.realImage_imageUnitaryFrame, hP, ← hgL]
  congr 1
  simpa using realImage_map_ofReal (isUnit_one (M := Matrix n n ℝ))

end UnitaryGroup

end Matrix
