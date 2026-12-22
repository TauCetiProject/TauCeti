/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Tangent.Basic
public import TauCeti.Algebra.Lie.SkewAdjoint

/-!
# Standard-module coordinates for symplectic tangent vectors

The tangent Lie algebra of the symplectic group identifies with the skew-adjoint
endomorphisms of its standard alternating module.
-/

public section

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

end TauCeti.Symplectic
