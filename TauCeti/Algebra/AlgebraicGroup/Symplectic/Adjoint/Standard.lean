/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Tangent.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.CounitPoints
public import TauCeti.Algebra.Lie.SkewAdjoint
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Adjoint.Basic
import TauCeti.LinearAlgebra.Matrix.BilinearForm

/-!
# The symplectic adjoint action in the standard representation

The tangent Lie algebra of the symplectic group identifies with the skew-adjoint
endomorphisms of its standard module. In these coordinates the adjoint action of
a point is conjugation by the corresponding linear automorphism.
-/

public section

open WithConv Matrix.GeneralLinearGroup Module

namespace TauCeti.Symplectic

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] (m : ℕ)

private theorem gram_standard :
    LinearMap.BilinForm.toMatrix
      ((Pi.basisFun B (Fin (m + m))).reindex finSumFinEquiv.symm)
      (Matrix.toBilin' (JFin m B)) = Matrix.J (Fin m) B := by
  rw [LinearMap.BilinForm.toMatrix_reindex, LinearMap.BilinForm.toMatrix_basisFun,
    LinearMap.BilinForm.toMatrix'_toBilin', Matrix.reindex_apply, Equiv.symm_symm, JFin_submatrix]

/-- The tangent Lie algebra in the coordinates of the standard symplectic module. -/
noncomputable def tangentLieEquivSkewAdjoint :
    Derivation R (coordinateHopfAlgebra R m)
        (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R m) B) ≃ₗ⁅B⁆
      skewAdjointLieSubalgebra (Matrix.toBilin' (JFin m B)) :=
  (tangentLieEquivSp m).trans
    (skewAdjointLieEquivOfBasis _ _ (gram_standard (B := B) m))

/-- The underlying endomorphism is the tangent matrix of the ambient general linear group. -/
@[simp]
theorem tangentLieEquivSkewAdjoint_apply_coe
    (d : Derivation R (coordinateHopfAlgebra R m)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R m) B)) :
    (tangentLieEquivSkewAdjoint m d).val =
      Matrix.toLin' (GeneralLinear.tangentMatrix (m + m)
        (HopfIdeal.quotientLieHom (B := B) (definingHopfIdeal R m) d)) := by
  refine (coe_skewAdjointLieEquivOfBasis_apply _ _ (gram_standard (B := B) m)
    (tangentLieEquivSp m d)).trans ?_
  rw [tangentLieEquivSp_apply, tangentMatrix_apply_coe]
  apply (Matrix.toLinAlgEquiv
    ((Pi.basisFun B (Fin (m + m))).reindex finSumFinEquiv.symm)).symm.injective
  rw [AlgEquiv.symm_apply_apply, Matrix.toLinAlgEquiv_symm]
  ext i j
  simp [LinearMap.toMatrixAlgEquiv_apply]

/-- In the standard representation the adjoint action is conjugation. -/
theorem tangentLieEquivSkewAdjoint_adDerivation
    (g : WithConv (coordinateHopfAlgebra R m →ₐ[R]
      Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R m) B))
    (d : Derivation R (coordinateHopfAlgebra R m)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R m) B)) :
    (tangentLieEquivSkewAdjoint m (Derivation.adDerivation B g d)).val =
      (toLin (pointsMulEquiv R m (A := B)
        (Bialgebra.CounitAlgebra.pointsMulEquiv R _ B g)).val).toLinearEquiv.lieConj
          (tangentLieEquivSkewAdjoint m d).val := by
  let p := Bialgebra.CounitAlgebra.pointsMulEquiv R _ B g
  let M := (pointsMulEquiv R m (A := B) p).val
  have he : GeneralLinear.counitPointsMulEquiv (m + m)
      (BialgHom.mapDomain (A := Bialgebra.CounitAlgebra R
        (GeneralLinear.coordinateHopfAlgebra R (m + m)) B)
        (Bialgebra.Quotient.mkBialgHom (definingHopfIdeal R m).toIdeal) g) = M := by
    refine Eq.trans ?_ (pointsMulEquiv_coe R m (A := B) p)
    rw [GeneralLinear.counitPointsMulEquiv_eq_pointsMulEquiv,
      ← Bialgebra.CounitAlgebra.pointsMulEquiv_eq_mapValue]
    apply congrArg (GeneralLinear.pointsMulEquiv (m + m))
    apply WithConv.ofConv_injective
    ext x
    erw [Bialgebra.CounitAlgebra.pointsMulEquiv_apply,
      CommHopfAlgCat.quotientPointsHom_apply_apply]
    unfold p
    rw [Bialgebra.CounitAlgebra.pointsMulEquiv_apply]
    erw [Bialgebra.CounitAlgebra.algEquivSelf_apply, BialgHom.mapDomain_apply_apply,
      Bialgebra.CounitAlgebra.algEquivSelf_apply]
    rfl
  rw [tangentLieEquivSkewAdjoint_apply_coe, HopfIdeal.quotientLieHom_adDerivation,
    GeneralLinear.tangentMatrix_adDerivation, he, tangentLieEquivSkewAdjoint_apply_coe,
    Matrix.toLin'_apply', Matrix.mulVecLin_mul, Matrix.mulVecLin_mul,
    LinearEquiv.lieConj_apply, LinearEquiv.conj_apply]
  rfl

end TauCeti.Symplectic
