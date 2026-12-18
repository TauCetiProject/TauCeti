/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Tangent.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.CounitPoints
public import TauCeti.Algebra.Lie.SkewAdjoint
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Adjoint.Basic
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

/-- The tangent Lie algebra in the coordinates of the standard symplectic module. -/
noncomputable def tangentLieEquivSkewAdjoint :
    Derivation R (coordinateHopfAlgebra R m)
        (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R m) B) ≃ₗ⁅B⁆
      skewAdjointLieSubalgebra (Matrix.toBilin' (JFin m B)) :=
  (tangentLieEquivSp m).trans
    (skewAdjointLieEquivOfBasis _ _ (toMatrix_reindex_toBilin'_JFin m B))

/-- The underlying endomorphism is the tangent matrix of the ambient general linear group. -/
@[simp]
theorem tangentLieEquivSkewAdjoint_apply_coe
    (d : Derivation R (coordinateHopfAlgebra R m)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R m) B)) :
    (tangentLieEquivSkewAdjoint m d).val =
      Matrix.toLin' (GeneralLinear.tangentMatrix (m + m)
        (HopfIdeal.quotientLieHom (B := B) (definingHopfIdeal R m) d)) := by
  refine (coe_skewAdjointLieEquivOfBasis_apply _ _ (toMatrix_reindex_toBilin'_JFin m B)
    (tangentLieEquivSp m d)).trans ?_
  rw [tangentLieEquivSp_apply, tangentMatrix_apply_coe]
  apply (Matrix.toLinAlgEquiv
    ((Pi.basisFun B (Fin (m + m))).reindex finSumFinEquiv.symm)).symm.injective
  rw [AlgEquiv.symm_apply_apply, Matrix.toLinAlgEquiv_symm]
  ext i j
  simp [LinearMap.toMatrixAlgEquiv_apply]

/-- The matrix of a counit-valued symplectic point, viewed in the ambient general linear
group, is its standard symplectic matrix after transport to the coefficient algebra. -/
@[simp]
theorem counitPointsMulEquiv_mapDomain_definingHopfIdeal
    (g : WithConv (coordinateHopfAlgebra R m →ₐ[R]
      Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R m) B)) :
    GeneralLinear.counitPointsMulEquiv (m + m)
      (BialgHom.mapDomain (A := Bialgebra.CounitAlgebra R
        (GeneralLinear.coordinateHopfAlgebra R (m + m)) B)
        (Bialgebra.Quotient.mkBialgHom (definingHopfIdeal R m).toIdeal) g) =
      (pointsMulEquiv R m (A := B)
        (Bialgebra.CounitAlgebra.pointsMulEquiv R (coordinateHopfAlgebra R m) B g)).val := by
  let p := Bialgebra.CounitAlgebra.pointsMulEquiv R (coordinateHopfAlgebra R m) B g
  have hInclusion : BialgHom.mapDomain (A := B)
      (Bialgebra.Quotient.mkBialgHom (definingHopfIdeal R m).toIdeal) p =
      CommHopfAlgCat.quotientPointsHom (GeneralLinear.coordinateHopfAlgebra R (m + m))
        (definingHopfIdeal R m) (CommAlgCat.of R B) p := by
    rw [← CommHopfAlgCat.hom_mkQuotient]
    exact (congrFun (CommHopfAlgCat.coe_quotientPointsHom
      (GeneralLinear.coordinateHopfAlgebra R (m + m)) (definingHopfIdeal R m)
      (CommAlgCat.of R B)) p).symm
  calc
    _ = GeneralLinear.pointsMulEquiv (m + m) (BialgHom.mapDomain (A := B)
          (Bialgebra.Quotient.mkBialgHom (definingHopfIdeal R m).toIdeal) p) := by
        simp only [GeneralLinear.counitPointsMulEquiv_eq_pointsMulEquiv,
          ← Bialgebra.CounitAlgebra.pointsMulEquiv_eq_mapValue,
          Bialgebra.CounitAlgebra.pointsMulEquiv_mapDomain, p]
    _ = _ := by
      rw [hInclusion]
      exact pointsMulEquiv_coe R m p

/-- In the standard representation the adjoint action is conjugation. -/
theorem tangentLieEquivSkewAdjoint_adDerivation
    (g : WithConv (coordinateHopfAlgebra R m →ₐ[R]
      Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R m) B))
    (d : Derivation R (coordinateHopfAlgebra R m)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R m) B)) :
    (tangentLieEquivSkewAdjoint m (Derivation.adDerivation B g d)).val =
      (GLSymplecticFin.toIsometryEquiv (pointsMulEquiv R m (A := B)
        (Bialgebra.CounitAlgebra.pointsMulEquiv R (coordinateHopfAlgebra R m)
          B g))).toLinearEquiv.lieConj (tangentLieEquivSkewAdjoint m d).val := by
  let M := (pointsMulEquiv R m (A := B)
    (Bialgebra.CounitAlgebra.pointsMulEquiv R (coordinateHopfAlgebra R m) B g)).val
  let X := GeneralLinear.tangentMatrix (m + m)
    (HopfIdeal.quotientLieHom (B := B) (definingHopfIdeal R m) d)
  have hAdjoint : GeneralLinear.tangentMatrix (m + m)
      (HopfIdeal.quotientLieHom (B := B) (definingHopfIdeal R m)
        (Derivation.adDerivation B g d)) = M.val * X * (M⁻¹).val := by
    rw [HopfIdeal.quotientLieHom_adDerivation, GeneralLinear.tangentMatrix_adDerivation,
      counitPointsMulEquiv_mapDomain_definingHopfIdeal]
  have hM : (toLin M).toLinearEquiv.toLinearMap = M.val.mulVecLin := coe_toLin M
  have hInv : (toLin M).toLinearEquiv.symm.toLinearMap = (M⁻¹).val.mulVecLin := by
    have h : (toLin M⁻¹).toLinearEquiv.toLinearMap = (M⁻¹).val.mulVecLin := coe_toLin M⁻¹
    rw [map_inv, LinearMap.GeneralLinearGroup.toLinearEquiv_inv] at h
    exact h
  have hConjugation : Matrix.toLin' (M.val * X * (M⁻¹).val) =
      (toLin M).toLinearEquiv.lieConj (Matrix.toLin' X) := by
    simp only [Matrix.toLin'_apply', Matrix.mulVecLin_mul, LinearEquiv.lieConj_apply,
      LinearEquiv.conj_apply, hM, hInv]
  have hTangent : (tangentLieEquivSkewAdjoint m d).val = Matrix.toLin' X :=
    tangentLieEquivSkewAdjoint_apply_coe m d
  calc
    _ = Matrix.toLin' (M.val * X * (M⁻¹).val) := by
      rw [tangentLieEquivSkewAdjoint_apply_coe, hAdjoint]
    _ = (toLin M).toLinearEquiv.lieConj (Matrix.toLin' X) := hConjugation
    _ = _ := by
      rw [hTangent, GLSymplecticFin.toIsometryEquiv_toLinearEquiv]

end TauCeti.Symplectic
