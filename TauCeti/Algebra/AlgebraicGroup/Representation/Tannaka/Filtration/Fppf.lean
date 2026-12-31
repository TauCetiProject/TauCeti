/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Quotient
public import TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.Filtration.Representability

/-!
# The split graded quotient on the affine fppf site

For a cocharacter of a bialgebra over a commutative ring, sheafification of its graded
tensor automorphism presheaf gives an internal group in fppf sheaves of types.
For a flat commutative Hopf algebra over a Noetherian ring, the sheafified quotient of the
parabolic by the dynamic unipotent subgroup is isomorphic to this internal group.
-/

public section

open CategoryTheory TauCeti TauCeti.Cocharacter TauCeti.Tannaka

namespace BialgHom

universe u v

section Graded

variable {k : Type u} [CommRing k] {H : Type v} [Semiring H] [Bialgebra k H]
  (l : H →ₐc[k] LaurentPolynomial k)

/-- The internal group in affine fppf sheaves obtained by sheafifying the graded tensor
automorphism presheaf of a cocharacter of a bialgebra over a commutative ring. -/
noncomputable def gradedTensorAutFppfGroupObject :
    Grp (Sheaf (CommAlgCat.fppfTopology k) (Type (max (u + 1) v))) := by
  let F := presheafToSheaf (CommAlgCat.fppfTopology k) (Type (max (u + 1) v))
  let _ : F.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  exact F.mapGrp.obj (Functor.toGrpObject
    (unopUnop (CommAlgCat.{u} k) ⋙ gradedTensorAutFunctor l))

/-- For a cocharacter of a bialgebra over a commutative ring, the graded fppf group object is the
image of the graded tensor automorphism presheaf, as a group object, under sheafification. -/
theorem gradedTensorAutFppfGroupObject_def :
    gradedTensorAutFppfGroupObject l =
      let F := presheafToSheaf (CommAlgCat.fppfTopology k) (Type (max (u + 1) v))
      let _ : F.Monoidal := Functor.Monoidal.ofChosenFiniteProducts F
      F.mapGrp.obj (Functor.toGrpObject
        (unopUnop (CommAlgCat.{u} k) ⋙ gradedTensorAutFunctor l)) := by
  rw [gradedTensorAutFppfGroupObject]

/-- The underlying fppf sheaf is obtained by sheafifying the graded automorphism presheaf. -/
@[simp]
theorem gradedTensorAutFppfGroupObject_X :
    (gradedTensorAutFppfGroupObject l).X =
      (presheafToSheaf (CommAlgCat.fppfTopology k) (Type (max (u + 1) v))).obj
        (unopUnop (CommAlgCat.{u} k) ⋙ gradedTensorAutFunctor l ⋙
          forget GrpCat.{max (u + 1) v}) :=
  (rfl)

end Graded

variable {k H : Type u} [CommRing k] [IsNoetherianRing k] [CommRing H] [HopfAlgebra k H]
  [Module.Flat k H] (l : H →ₐc[k] LaurentPolynomial k)

/-- For a cocharacter of a flat affine group over a Noetherian ring, the Levi represents the graded
tensor automorphism group on the affine fppf site. -/
noncomputable def gradedTensorAutFppfPointsIso :
    CommHopfAlgCat.pointsFppfGroupObject
      (CommHopfAlgCat.quotient (.of k H) (leviDefiningHopfIdeal l)) ≅
    gradedTensorAutFppfGroupObject l := by
  let F := presheafToSheaf (CommAlgCat.fppfTopology k) (Type (u + 1))
  let _ : F.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  -- The points group object and the graded group use this same sheafification functor.
  exact F.mapGrp.mapIso (Functor.toGrpObjectIso
    (Functor.isoWhiskerLeft (unopUnop (CommAlgCat.{u} k)) (gradedTensorAutPointsIso l)))

/-- The forward comparison on underlying sheaves is induced by the corresponding
map of points. -/
@[simp]
theorem gradedTensorAutFppfPointsIso_hom_hom_hom :
    (l.gradedTensorAutFppfPointsIso).hom.hom.hom =
      eqToHom ((CommHopfAlgCat.pointsFppfGroupObject_X_eq
        (CommHopfAlgCat.quotient (.of k H) (leviDefiningHopfIdeal l))).trans
          (congrArg _ (CommHopfAlgCat.pointsPresheafGrp_X_eq _))) ≫
      (presheafToSheaf (CommAlgCat.fppfTopology k) (Type (u + 1))).map
        (Functor.whiskerRight (Functor.whiskerLeft (unopUnop (CommAlgCat.{u} k))
          l.gradedTensorAutPointsIso.hom) (forget GrpCat.{u + 1})) ≫
      eqToHom (l.gradedTensorAutFppfGroupObject_X).symm := by
  -- Both carrier identifications are definitional, so the transports act by identity.
  rfl

/-- The inverse comparison on underlying sheaves is induced by the corresponding
map of points. -/
@[simp]
theorem gradedTensorAutFppfPointsIso_inv_hom_hom :
    (l.gradedTensorAutFppfPointsIso).inv.hom.hom =
      eqToHom (l.gradedTensorAutFppfGroupObject_X) ≫
      (presheafToSheaf (CommAlgCat.fppfTopology k) (Type (u + 1))).map
        (Functor.whiskerRight (Functor.whiskerLeft (unopUnop (CommAlgCat.{u} k))
          l.gradedTensorAutPointsIso.inv) (forget GrpCat.{u + 1})) ≫
      eqToHom ((CommHopfAlgCat.pointsFppfGroupObject_X_eq
        (CommHopfAlgCat.quotient (.of k H) (leviDefiningHopfIdeal l))).trans
          (congrArg _ (CommHopfAlgCat.pointsPresheafGrp_X_eq _))).symm := by
  -- Both carrier identifications are definitional, so the transports act by identity.
  rfl

/-- For a cocharacter of a flat affine group over a Noetherian ring, the fppf quotient of the
parabolic by the dynamic unipotent subgroup is the graded tensor automorphism group. -/
noncomputable def parabolicFppfQuotientIsoGradedTensorAut :
    CommHopfAlgCat.fppfQuotientSheaf
        (CommHopfAlgCat.quotient (.of k H) (parabolicDefiningHopfIdeal l))
        (l.unipotentDefiningHopfIdeal.map
          (CommHopfAlgCat.mkQuotient (.of k H) (parabolicDefiningHopfIdeal l)).hom)
        l.isNormal_unipotentDefiningHopfIdeal_map_parabolic ≅
      gradedTensorAutFppfGroupObject l :=
  l.parabolicLeviFppfQuotientIso ≪≫ gradedTensorAutFppfPointsIso l

/-- The fppf quotient projection acts by the dynamic limit under graded reconstruction. -/
@[simp↓, reassoc (attr := simp↓)]
theorem fppfQuotientProjection_comp_parabolicFppfQuotientIsoGradedTensorAut_hom :
    CommHopfAlgCat.fppfQuotientProjection
        (CommHopfAlgCat.quotient (.of k H) (parabolicDefiningHopfIdeal l))
        (l.unipotentDefiningHopfIdeal.map
          (CommHopfAlgCat.mkQuotient (.of k H) (parabolicDefiningHopfIdeal l)).hom)
        l.isNormal_unipotentDefiningHopfIdeal_map_parabolic ≫
        (parabolicFppfQuotientIsoGradedTensorAut l).hom =
      CommHopfAlgCat.pointsFppfGroupObjectMap l.parabolicLimitToLeviCoordinateMap ≫
        (gradedTensorAutFppfPointsIso l).hom := by
  rw [parabolicFppfQuotientIsoGradedTensorAut, Iso.trans_hom,
    l.fppfQuotientProjection_comp_parabolicLeviFppfQuotientIso_hom_assoc]

/-- Composing the represented projection with the inverse recovers the fppf quotient map. -/
@[simp↓, reassoc (attr := simp↓)]
theorem comp_parabolicFppfQuotientIsoGradedTensorAut_inv_eq_fppfQuotientProjection :
    CommHopfAlgCat.pointsFppfGroupObjectMap l.parabolicLimitToLeviCoordinateMap ≫
        (gradedTensorAutFppfPointsIso l).hom ≫
        (parabolicFppfQuotientIsoGradedTensorAut l).inv =
      CommHopfAlgCat.fppfQuotientProjection
        (CommHopfAlgCat.quotient (.of k H) (parabolicDefiningHopfIdeal l))
        (l.unipotentDefiningHopfIdeal.map
          (CommHopfAlgCat.mkQuotient (.of k H) (parabolicDefiningHopfIdeal l)).hom)
        l.isNormal_unipotentDefiningHopfIdeal_map_parabolic := by
  rw [← Category.assoc, Iso.comp_inv_eq]
  exact (l.fppfQuotientProjection_comp_parabolicFppfQuotientIsoGradedTensorAut_hom).symm

end BialgHom
