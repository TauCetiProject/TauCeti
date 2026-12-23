/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Tangent.Standard
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Adjoint.Basic

import TauCeti.LinearAlgebra.LinearEquiv.Basic

/-!
# The symplectic adjoint action in the standard representation

The tangent Lie algebra of the symplectic group identifies with the skew-adjoint
endomorphisms of its standard module. In these coordinates the adjoint action of
a point is conjugation by the corresponding linear automorphism.
-/

public section

open WithConv Matrix.GeneralLinearGroup Module

namespace TauCeti.Symplectic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] (m : ℕ)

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
  have hM : ((toLin M).toLinearEquiv : Module.End B (Fin (m + m) → B)) =
      M.val.mulVecLin := coe_toLin M
  have hMinv : ((toLin M).toLinearEquiv.symm : Module.End B (Fin (m + m) → B)) =
      (M⁻¹).val.mulVecLin := by
    rw [LinearEquiv.symm_eq_inv, ← LinearMap.GeneralLinearGroup.toLinearEquiv_inv, ← map_inv]
    exact coe_toLin M⁻¹
  have hConjugation : Matrix.toLin' (M.val * X * (M⁻¹).val) =
      (toLin M).toLinearEquiv.lieConj (Matrix.toLin' X) := by
    rw [LinearEquiv.lieConj_apply, LinearEquiv.conj_apply, hM, hMinv]
    simp only [Matrix.toLin'_apply', Matrix.mulVecLin_mul]
  calc
    _ = Matrix.toLin' (M.val * X * (M⁻¹).val) := by
      rw [tangentLieEquivSkewAdjoint_apply_coe, hAdjoint]
    _ = (toLin M).toLinearEquiv.lieConj (Matrix.toLin' X) := hConjugation
    _ = _ := by
      rw [tangentLieEquivSkewAdjoint_apply_coe, GLSymplecticFin.toIsometryEquiv_toLinearEquiv]

variable {m} {H : Type*} [CommRing H] [_root_.HopfAlgebra R H]

/-- The differential of a map into the symplectic group intertwines the adjoint action
of a point with conjugation by its standard symplectic matrix. -/
theorem _root_.BialgHom.tangentLieEquivSkewAdjoint_derivationCompLieHom_adDerivation {A : Type*}
    [CommRing A] [Algebra R A]
    (f : coordinateHopfAlgebra R m →ₐc[R] H) (x : H →ₐ[R] A)
    (d : Derivation R H (Bialgebra.CounitAlgebra R H A)) :
    (tangentLieEquivSkewAdjoint m (derivationCompLieHom (B := A) f
      (Derivation.adDerivation A (Derivation.pointInCounitAlgebra A (toConv x)) d))).val =
      (GLSymplecticFin.toIsometryEquiv (pointsMulEquiv R m (A := A)
        (toConv (x.comp f.toAlgHom)))).toLinearEquiv.lieConj
        (tangentLieEquivSkewAdjoint m (derivationCompLieHom (B := A) f d)).val := by
  let g := Derivation.pointInCounitAlgebra A (toConv x)
  let g' := BialgHom.mapDomain (A := Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R m) A) f g
  let d' := derivationCompLieHom (B := A) f d
  have hDifferential : derivationCompLieHom (B := A) f (Derivation.adDerivation A g d) =
      Derivation.adDerivation A g' d' := by
    simpa only [g', d', derivationCompLieHom_apply] using derivationComp_adDerivation f g d
  have hPoint : Bialgebra.CounitAlgebra.pointsMulEquiv R (coordinateHopfAlgebra R m) A g' =
      toConv (x.comp f.toAlgHom) := by
    dsimp only [g', g]
    rw [Bialgebra.CounitAlgebra.pointsMulEquiv_mapDomain,
      Derivation.pointInCounitAlgebra_eq_pointsMulEquiv_symm, MulEquiv.apply_symm_apply,
      BialgHom.mapDomain_apply]
  calc
    _ = (tangentLieEquivSkewAdjoint m (Derivation.adDerivation A g' d')).val := by
      rw [hDifferential]
    _ = _ := by
      simpa only [hPoint, d'] using tangentLieEquivSkewAdjoint_adDerivation m g' d'

end TauCeti.Symplectic
