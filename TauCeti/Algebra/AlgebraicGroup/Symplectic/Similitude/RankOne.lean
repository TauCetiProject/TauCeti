/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Determinant.Basic
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda

/-!
# The coordinate Hopf algebra of `GSp₂`

Over a commutative ring, the projection `(h, r) ↦ h` identifies `GSp₂` with `GL₂` because
the unique multiplier of an invertible two-by-two matrix is its determinant.
`TauCeti.SymplecticSimilitude.coordinateIsoGLTwo` realizes this identification on
coordinate Hopf algebras. Its inverse pulls back functions along the matrix projection,
and its forward map sends the multiplier to the generic determinant.

The construction uses the rank-one point equivalence
`TauCeti.SymplecticSimilitude.pointsMulEquivGLTwo` and the fully faithful functor of points.
-/

public section

open CategoryTheory WithConv
open TauCeti.ConstantFormSimilitude (inl coordinateMap multiplierCoordinateMap)

namespace TauCeti.SymplecticSimilitude

universe u

variable (R : Type u) [CommRing R]

/-- The canonical Hopf-algebra isomorphism `O(GSp₂) ≅ O(GL₂)` over any commutative base ring. -/
noncomputable def coordinateIsoGLTwo :
    coordinateHopfAlgebra R 1 ≅ GeneralLinear.coordinateHopfAlgebra R 2 := by
  let f := inl R 2 ≫ coordinateMap R 2 (JFin 1 R)
  haveI : IsIso (CommHopfAlgCat.Hom.mapPointsFunctor.{u, u, u} f) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro A
    apply (ConcreteCategory.isIso_iff_bijective _).2
    let e := GeneralLinear.pointsMulEquiv (R := R) (A := A) 2
    have h : e ∘ (CommHopfAlgCat.Hom.mapPointsFunctor f).app A = pointsMulEquivGLTwo R A :=
      funext fun p ↦
        (ConstantFormSimilitude.pointsMulEquiv_matrixProjection R 2 (JFin 1 R) A p).trans
          (pointsMulEquivGLTwo_apply p).symm
    exact Function.Bijective.of_comp_left (h ▸ (pointsMulEquivGLTwo R A).bijective) e.injective
  haveI := CommHopfAlgCat.isIso_of_isIso_mapPointsFunctor f
  exact (asIso f).symm

/-- The inverse is pullback along the matrix projection `GSp₂ → GL₂`. -/
-- Keep the inverse intact for the generic isomorphism cancellation lemmas.
theorem coordinateIsoGLTwo_inv :
    (coordinateIsoGLTwo R).inv = inl R 2 ≫ coordinateMap R 2 (JFin 1 R) := by
  simp only [coordinateIsoGLTwo, Iso.symm_inv, asIso_hom]

/-- The forward isomorphism recovers every function pulled back from the matrix factor. -/
-- Simplify before the composite is expanded into two applications.
@[simp↓]
theorem coordinateIsoGLTwo_hom_matrixProjection (x : GeneralLinear.coordinateHopfAlgebra R 2) :
    (coordinateIsoGLTwo R).hom.hom
      ((inl R 2 ≫ coordinateMap R 2 (JFin 1 R)).hom x) = x := by
  rw [← coordinateIsoGLTwo_inv]
  exact (coordinateIsoGLTwo R).inv_hom_id_apply x

/-- Under the rank-one isomorphism the multiplier coordinate is the generic determinant. -/
@[simp↓]
theorem coordinateIsoGLTwo_hom_multiplier :
    (coordinateIsoGLTwo R).hom.hom ((multiplierCoordinateMap R 2 (JFin 1 R)).hom
      (LaurentPolynomial.T 1)) = GeneralLinear.determinantGroupLike R 2 := by
  let A := CommAlgCat.of R (GeneralLinear.coordinateHopfAlgebra R 2)
  let p := toConv (coordinateIsoGLTwo R).hom.hom.toAlgHom
  calc
    _ = ((multiplierPoints R 1 A (pointsMulEquiv R 1 A p) : Aˣ) : A) := by
      rw [multiplierPoints_pointsMulEquiv, ofConv_toConv, BialgHom.coe_toAlgHom]
    _ = _ := by
      rw [← det_pointsMulEquivGLTwo, pointsMulEquivGLTwo_apply,
        ← ConstantFormSimilitude.pointsMulEquiv_matrixProjection R 2 (JFin 1 R) A p]
      simp only [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply _ A p,
        Matrix.GeneralLinearGroup.val_det_apply, GeneralLinear.pointsMulEquiv_apply,
        ← GeneralLinear.point_apply_determinantGroupLike, AlgHom.comp_apply, p,
        BialgHom.coe_toAlgHom, coordinateIsoGLTwo_hom_matrixProjection R]

end TauCeti.SymplecticSimilitude
