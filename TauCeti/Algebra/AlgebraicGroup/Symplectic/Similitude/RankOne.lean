/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Determinant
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

universe u w

variable (R : Type u) [CommRing R]

private theorem pointsMulEquiv_matrixProjection (A : CommAlgCat.{w} R)
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R 1) A) :
    GeneralLinear.pointsMulEquiv 2
      ((CommHopfAlgCat.Hom.mapPointsFunctor (inl R 2 ≫ coordinateMap R 2 (JFin 1 R))).app A p) =
        pointsMulEquivGLTwo R A p := by
  rw [pointsMulEquivGLTwo_apply, ← ConstantFormSimilitude.pointsMulEquiv_coe R 2 (JFin 1 R) p,
    ConstantFormSimilitude.ambientPointsMulEquiv_apply,
    CommHopfAlgCat.Hom.mapPointsFunctor_comp_app_apply, ConstantFormSimilitude.coordinateMap_def]
  rfl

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
      funext (pointsMulEquiv_matrixProjection R A)
    exact Function.Bijective.of_comp_left (h ▸ (pointsMulEquivGLTwo R A).bijective) e.injective
  haveI := CommHopfAlgCat.isIso_of_isIso_mapPointsFunctor f
  exact (asIso f).symm

/-- The inverse is pullback along the matrix projection `GSp₂ → GL₂`. -/
@[simp]
theorem coordinateIsoGLTwo_inv :
    (coordinateIsoGLTwo R).inv = inl R 2 ≫ coordinateMap R 2 (JFin 1 R) :=
  (rfl)

/-- Under the rank-one isomorphism the multiplier coordinate is the generic determinant. -/
@[simp]
theorem coordinateIsoGLTwo_hom_multiplier :
    (coordinateIsoGLTwo R).hom.hom ((multiplierCoordinateMap R 2 (JFin 1 R)).hom
      (LaurentPolynomial.T 1)) = GeneralLinear.determinantGroupLike R 2 := by
  let A := CommAlgCat.of R (GeneralLinear.coordinateHopfAlgebra R 2)
  let p := toConv (coordinateIsoGLTwo R).hom.hom.toAlgHom
  have h := pointsMulEquiv_matrixProjection R A p
  rw [← coordinateIsoGLTwo_inv, CommHopfAlgCat.Hom.mapPointsFunctor_app_apply] at h
  have hid : p.ofConv.comp (coordinateIsoGLTwo R).inv.hom.toAlgHom = AlgHom.id R _ :=
    congrArg (fun f ↦ (_root_.CommHopfAlgCat.Hom.hom f).toAlgHom)
      (coordinateIsoGLTwo R).inv_hom_id
  rw [hid] at h
  calc
    _ = ((multiplierPoints R 1 A (pointsMulEquiv R 1 A p) : Aˣ) : A) :=
      (multiplierPoints_pointsMulEquiv p).symm
    _ = _ := by
      rw [← det_pointsMulEquivGLTwo, ← h, Matrix.GeneralLinearGroup.val_det_apply,
        GeneralLinear.pointsMulEquiv_apply, ← GeneralLinear.point_apply_determinantGroupLike]
      rfl

end TauCeti.SymplecticSimilitude
