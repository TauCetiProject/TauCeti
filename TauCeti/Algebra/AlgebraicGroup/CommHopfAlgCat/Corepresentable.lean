/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Grp.RepresentableBy
public import TauCeti.CategoryTheory.Yoneda

/-!
# The Hopf algebra of a corepresentable group functor

An affine group over a commutative ring `R` is often given by its functor of points: a functor
`F` from commutative `R`-algebras to groups, together with a commutative `R`-algebra `T` and a
natural bijection between `F(A)` and the algebra homomorphisms `T →ₐ[R] A`. The group laws of the
`F(A)` then make `T` a Hopf algebra, by the Yoneda lemma. This file performs that transport once:
from a corepresentation `e` of the underlying set-valued functor of `F` by `T` it builds the
commutative Hopf algebra `TauCeti.CommHopfAlgCat.ofCorepresentableBy F e`, with

* underlying algebra `T` (`TauCeti.CommHopfAlgCat.ofCorepresentableByAlgEquiv`);
* group of `A`-points `F(A)`, for the convolution product of algebra homomorphisms, through the
  given bijection (`TauCeti.CommHopfAlgCat.ofCorepresentableByPointsMulEquiv`), naturally in `A`
  (`TauCeti.CommHopfAlgCat.ofCorepresentableByPointsIso`).

Morphisms of Hopf algebras into and out of `ofCorepresentableBy F e` are then constructed on
points: a natural transformation between `F` and the functor of points of a commutative Hopf
algebra `K` is induced by a morphism between `K` and `ofCorepresentableBy F e`
(`TauCeti.CommHopfAlgCat.toOfCorepresentableBy`,
`TauCeti.CommHopfAlgCat.fromOfCorepresentableBy`).

The comultiplication, counit and antipode are never written down: the structure is Mathlib's
`CategoryTheory.GrpObj.ofRepresentableBy` on the object `op T` of the cartesian monoidal category
`(CommAlgCat R)ᵒᵖ`, carried across the equivalence `commHopfAlgCatEquivCogrpCommAlgCat` between
commutative Hopf algebras and cogroup objects.

## Main declarations

* `TauCeti.CommHopfAlgCat.ofCorepresentableBy`: the commutative Hopf algebra of a corepresentable
  group functor.
* `TauCeti.CommHopfAlgCat.ofCorepresentableByAlgEquiv`: its underlying algebra is the
  corepresenting algebra.
* `TauCeti.CommHopfAlgCat.ofCorepresentableByPointsMulEquiv`: its groups of points are the values
  of the functor.
* `TauCeti.CommHopfAlgCat.ofCorepresentableByPointsIso`: its functor of points is the functor.
* `TauCeti.CommHopfAlgCat.toOfCorepresentableBy` and
  `TauCeti.CommHopfAlgCat.fromOfCorepresentableBy`: morphisms of Hopf algebras from natural
  transformations of functors of points, with their formulas on points.

## See also

* `Mathlib.Algebra.Category.CommHopfAlgCat`: the equivalence
  `commHopfAlgCatEquivCogrpCommAlgCat`.
* `TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda`: the group-object Yoneda equivalence,
  and `TauCeti.CommHopfAlgCat.essImage_pointsFunctor`, which says that a group functor with
  corepresentable underlying functor is isomorphic to the functor of points of some commutative
  Hopf algebra. The construction of this file keeps the corepresenting algebra as the underlying
  algebra and the given bijections as the points isomorphisms.
* `TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.SemidirectProduct`: the same transport for the
  semidirect product of an internal action.
-/

public section

open CategoryTheory Opposite WithConv
open scoped CategoryTheory.MonObj

namespace TauCeti.CommHopfAlgCat

universe u

variable {R : Type u} [CommRing R] (F : CommAlgCat.{u} R ⥤ GrpCat.{u}) {T : CommAlgCat.{u} R}
  (e : (F ⋙ forget GrpCat.{u}).CorepresentableBy T)

/-- The group object structure on `op T` in the opposite of the category of commutative
`R`-algebras whose groups of points are the values of the group functor `F` corepresented by
`T`. -/
@[instance_reducible]
noncomputable def grpObjOfCorepresentableBy : GrpObj (op T) :=
  GrpObj.ofRepresentableBy (op T) (unopUnop (CommAlgCat.{u} R) ⋙ F) e.unopUnop

/-- The commutative Hopf algebra of a group functor `F` on commutative `R`-algebras whose
underlying set-valued functor is corepresented by `T`: the algebra `T`, with the Hopf algebra
structure for which the corepresenting bijections are isomorphisms of groups
(`TauCeti.CommHopfAlgCat.ofCorepresentableByPointsMulEquiv`). -/
noncomputable def ofCorepresentableBy : _root_.CommHopfAlgCat.{u} R :=
  (commHopfAlgCatEquivCogrpCommAlgCat R).inverse.obj
    (op { X := op T, grp := grpObjOfCorepresentableBy F e })

/-- The underlying algebra of the Hopf algebra of a corepresentable group functor is the
corepresenting algebra. -/
noncomputable def ofCorepresentableByAlgEquiv : ofCorepresentableBy F e ≃ₐ[R] T :=
  AlgEquiv.refl

/-- The group of `A`-points of the Hopf algebra of a corepresentable group functor `F` is
`F(A)`: an algebra homomorphism to `A` corresponds to its classifying element. -/
noncomputable def ofCorepresentableByPointsMulEquiv (A : CommAlgCat.{u} R) :
    WithConv (ofCorepresentableBy F e →ₐ[R] A) ≃* F.obj A where
  toFun x := e.homEquiv
    (CommAlgCat.ofHom (x.ofConv.comp (ofCorepresentableByAlgEquiv F e).symm.toAlgHom))
  invFun y := toConv ((e.homEquiv.symm y).hom.comp (ofCorepresentableByAlgEquiv F e).toAlgHom)
  left_inv x := by
    apply WithConv.ofConv_injective
    ext t
    simp
  right_inv y := by
    simp [AlgHom.comp_assoc]
  map_mul' x y := by
    let _ := grpObjOfCorepresentableBy F e
    have key (z : WithConv (ofCorepresentableBy F e →ₐ[R] A)) :
        e.unopUnop.homMulEquiv (F := unopUnop (CommAlgCat.{u} R) ⋙ F) (op A)
            ((grpObjPointsMulEquiv
              (ofCorepresentableBy F e) (op A)).symm z) =
          e.homEquiv (CommAlgCat.ofHom
            (z.ofConv.comp (ofCorepresentableByAlgEquiv F e).symm.toAlgHom)) := by
      rw [grpObjPointsMulEquiv_symm_apply]
      -- `Functor.RepresentableBy.homEquiv'` is by definition `homEquiv` read in the concrete
      -- category of groups, so the second step applies up to that unfolding.
      exact (Functor.RepresentableBy.homMulEquiv_apply
        (F := unopUnop (CommAlgCat.{u} R) ⋙ F) e.unopUnop _).trans
          (e.unopUnop_homEquiv_apply _)
    simp only [← key]
    exact (congrArg _ (map_mul _ x y)).trans (map_mul _ _ _)

/-- The points isomorphism sends an algebra homomorphism to its classifying element. -/
theorem ofCorepresentableByPointsMulEquiv_apply (A : CommAlgCat.{u} R)
    (x : WithConv (ofCorepresentableBy F e →ₐ[R] A)) :
    ofCorepresentableByPointsMulEquiv F e A x =
      e.homEquiv
        (CommAlgCat.ofHom (x.ofConv.comp (ofCorepresentableByAlgEquiv F e).symm.toAlgHom)) :=
  (rfl)

/-- The inverse of the points isomorphism sends an element of `F(A)` to the algebra
homomorphism it classifies. -/
theorem ofConv_ofCorepresentableByPointsMulEquiv_symm_apply (A : CommAlgCat.{u} R) (y : F.obj A) :
    ((ofCorepresentableByPointsMulEquiv F e A).symm y).ofConv =
      (e.homEquiv.symm y).hom.comp (ofCorepresentableByAlgEquiv F e).toAlgHom :=
  (rfl)

/-- The points isomorphisms are natural in the value algebra. -/
theorem map_ofCorepresentableByPointsMulEquiv {A B : CommAlgCat.{u} R} (φ : A ⟶ B)
    (x : WithConv (ofCorepresentableBy F e →ₐ[R] A)) :
    F.map φ (ofCorepresentableByPointsMulEquiv F e A x) =
      ofCorepresentableByPointsMulEquiv F e B (AlgHom.mapValue φ.hom x) := by
  rw [ofCorepresentableByPointsMulEquiv_apply, ofCorepresentableByPointsMulEquiv_apply,
    AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_assoc]
  exact (e.homEquiv_comp φ _).symm

/-- The functor of points of the Hopf algebra of a corepresentable group functor is that
functor, through the points isomorphisms
`TauCeti.CommHopfAlgCat.ofCorepresentableByPointsMulEquiv`. -/
noncomputable def ofCorepresentableByPointsIso :
    TauCeti.HopfAlgebra.pointsFunctor (R := R) (H := ofCorepresentableBy F e) ≅ F :=
  NatIso.ofComponents (fun A ↦ (ofCorepresentableByPointsMulEquiv F e A).toGrpIso)
    fun {A B} φ ↦ by
      ext x
      exact ((congrArg (ofCorepresentableByPointsMulEquiv F e B)
        (TauCeti.HopfAlgebra.pointsFunctor_map_eq_mapValue φ x)).trans
          (map_ofCorepresentableByPointsMulEquiv F e φ x).symm)

/-- The components of the isomorphism of functors of points are the points isomorphisms. -/
@[simp]
theorem ofCorepresentableByPointsIso_hom_app_apply (A : CommAlgCat.{u} R)
    (x : WithConv (ofCorepresentableBy F e →ₐ[R] A)) :
    (ofCorepresentableByPointsIso F e).hom.app A x = ofCorepresentableByPointsMulEquiv F e A x :=
  (rfl)

/-- The components of the inverse isomorphism of functors of points are the inverse points
isomorphisms. -/
@[simp]
theorem ofCorepresentableByPointsIso_inv_app_apply (A : CommAlgCat.{u} R) (y : F.obj A) :
    (ofCorepresentableByPointsIso F e).inv.app A y =
      (ofCorepresentableByPointsMulEquiv F e A).symm y :=
  (rfl)

variable {F e} {K : _root_.CommHopfAlgCat.{u} R}

/-- The morphism of Hopf algebras from `K` induced by a natural transformation `β` of group
functors from a corepresentable group functor `F` to the functor of points of `K`. On points it
is `β` (`TauCeti.CommHopfAlgCat.mapDomain_toOfCorepresentableBy`). -/
noncomputable def toOfCorepresentableBy
    (β : F ⟶ TauCeti.HopfAlgebra.pointsFunctor (R := R) (H := K)) :
    K ⟶ ofCorepresentableBy F e :=
  homOfPointsMap ((ofCorepresentableByPointsIso F e).hom ≫ β)

/-- On points, `TauCeti.CommHopfAlgCat.toOfCorepresentableBy β` is `β`. -/
theorem mapDomain_toOfCorepresentableBy
    (β : F ⟶ TauCeti.HopfAlgebra.pointsFunctor (R := R) (H := K)) (A : CommAlgCat.{u} R)
    (x : WithConv (ofCorepresentableBy F e →ₐ[R] A)) :
    BialgHom.mapDomain (toOfCorepresentableBy (e := e) β).hom x =
      β.app A (ofCorepresentableByPointsMulEquiv F e A x) :=
  congrArg (fun τ ↦ τ.app A x) (mapPointsFunctor_homOfPointsMap
    ((ofCorepresentableByPointsIso F e).hom ≫ β))

/-- The morphism of Hopf algebras to `K` induced by a natural transformation `α` of group
functors from the functor of points of `K` to a corepresentable group functor `F`. On points it
is `α`
(`TauCeti.CommHopfAlgCat.ofCorepresentableByPointsMulEquiv_mapDomain_fromOfCorepresentableBy`). -/
noncomputable def fromOfCorepresentableBy
    (α : TauCeti.HopfAlgebra.pointsFunctor (R := R) (H := K) ⟶ F) :
    ofCorepresentableBy F e ⟶ K :=
  homOfPointsMap (α ≫ (ofCorepresentableByPointsIso F e).inv)

/-- On points, `TauCeti.CommHopfAlgCat.fromOfCorepresentableBy α` is `α`. -/
theorem ofCorepresentableByPointsMulEquiv_mapDomain_fromOfCorepresentableBy
    (α : TauCeti.HopfAlgebra.pointsFunctor (R := R) (H := K) ⟶ F) (A : CommAlgCat.{u} R)
    (x : WithConv (K →ₐ[R] A)) :
    ofCorepresentableByPointsMulEquiv F e A
        (BialgHom.mapDomain (fromOfCorepresentableBy (e := e) α).hom x) =
      α.app A x :=
  (MulEquiv.eq_symm_apply _).mp
    (congrArg (fun τ ↦ τ.app A x) (mapPointsFunctor_homOfPointsMap
      (α ≫ (ofCorepresentableByPointsIso F e).inv)))

end TauCeti.CommHopfAlgCat
