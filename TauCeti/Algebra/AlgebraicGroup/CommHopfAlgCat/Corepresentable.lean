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
commutative Hopf algebra `F.commHopfAlgCatOfCorepresentableBy e`, with

* underlying algebra `T` (`CategoryTheory.Functor.commHopfAlgCatOfCorepresentableByAlgEquiv`);
* group of `A`-points `F(A)`, for the convolution product of algebra homomorphisms, through the
  given bijection (`CategoryTheory.Functor.commHopfAlgCatOfCorepresentableByPointsMulEquiv`),
  naturally in `A` (`CategoryTheory.Functor.commHopfAlgCatOfCorepresentableByPointsIso`).

Morphisms of Hopf algebras into and out of `F.commHopfAlgCatOfCorepresentableBy e` are then
constructed on points: a natural transformation between `F` and the functor of points of a
commutative Hopf algebra `K` is induced by a morphism between `K` and
`F.commHopfAlgCatOfCorepresentableBy e`
(`CategoryTheory.NatTrans.homToCommHopfAlgCatOfCorepresentableBy`,
`CategoryTheory.NatTrans.homFromCommHopfAlgCatOfCorepresentableBy`).

The comultiplication, counit and antipode are never written down: the structure is Mathlib's
`CategoryTheory.GrpObj.ofRepresentableBy` on the object `op T` of the cartesian monoidal category
`(CommAlgCat R)ᵒᵖ`, carried across the equivalence `commHopfAlgCatEquivCogrpCommAlgCat` between
commutative Hopf algebras and cogroup objects.

## Main declarations

* `CategoryTheory.Functor.commHopfAlgCatOfCorepresentableBy`: the commutative Hopf algebra of a
  corepresentable group functor.
* `CategoryTheory.Functor.commHopfAlgCatOfCorepresentableByAlgEquiv`: its underlying algebra is
  the corepresenting algebra.
* `CategoryTheory.Functor.commHopfAlgCatOfCorepresentableByPointsMulEquiv`: its groups of points
  are the values of the functor.
* `CategoryTheory.Functor.commHopfAlgCatOfCorepresentableByPointsIso`: its functor of points is
  the functor.
* `CategoryTheory.NatTrans.homToCommHopfAlgCatOfCorepresentableBy` and
  `CategoryTheory.NatTrans.homFromCommHopfAlgCatOfCorepresentableBy`: morphisms of Hopf algebras
  from natural transformations of functors of points, with their formulas on points.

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

open Opposite WithConv TauCeti TauCeti.CommHopfAlgCat
open scoped CategoryTheory.MonObj

namespace CategoryTheory

universe u

variable {R : Type u} [CommRing R] (F : CommAlgCat.{u} R ⥤ GrpCat.{u}) {T : CommAlgCat.{u} R}
  (e : (F ⋙ forget GrpCat.{u}).CorepresentableBy T)

/-- The group object structure on `op T` in the opposite of the category of commutative
`R`-algebras whose groups of points are the values of the group functor `F` corepresented by
`T`. -/
@[instance_reducible]
noncomputable def Functor.grpObjOfCorepresentableBy : GrpObj (op T) :=
  GrpObj.ofRepresentableBy (op T) (unopUnop (CommAlgCat.{u} R) ⋙ F) e.unopUnop

/-- The commutative Hopf algebra of a group functor `F` on commutative `R`-algebras whose
underlying set-valued functor is corepresented by `T`: the algebra `T`, with the Hopf algebra
structure for which the corepresenting bijections are isomorphisms of groups
(`CategoryTheory.Functor.commHopfAlgCatOfCorepresentableByPointsMulEquiv`). -/
noncomputable def Functor.commHopfAlgCatOfCorepresentableBy : _root_.CommHopfAlgCat.{u} R :=
  (commHopfAlgCatEquivCogrpCommAlgCat R).inverse.obj
    (op { X := op T, grp := F.grpObjOfCorepresentableBy e })

/-- The underlying algebra of the Hopf algebra of a corepresentable group functor is the
corepresenting algebra. -/
noncomputable def Functor.commHopfAlgCatOfCorepresentableByAlgEquiv :
    F.commHopfAlgCatOfCorepresentableBy e ≃ₐ[R] T :=
  AlgEquiv.refl

/-- The group of `A`-points of the Hopf algebra of a corepresentable group functor `F` is
`F(A)`: an algebra homomorphism to `A` corresponds to its classifying element
(`CategoryTheory.Functor.commHopfAlgCatOfCorepresentableByPointsMulEquiv_apply`). It is the
composite of the points isomorphism `TauCeti.CommHopfAlgCat.grpObjPointsMulEquiv` of the group
object of the Hopf algebra with the isomorphism
`CategoryTheory.Functor.RepresentableBy.homMulEquiv` of the representing presheaf of groups. -/
noncomputable def Functor.commHopfAlgCatOfCorepresentableByPointsMulEquiv
    (A : CommAlgCat.{u} R) :
    WithConv (F.commHopfAlgCatOfCorepresentableBy e →ₐ[R] A) ≃* F.obj A :=
  letI := F.grpObjOfCorepresentableBy e
  (grpObjPointsMulEquiv (F.commHopfAlgCatOfCorepresentableBy e) (op A)).symm.trans
    (e.unopUnop.homMulEquiv (F := unopUnop (CommAlgCat.{u} R) ⋙ F) (op A))

/-- The points isomorphism sends an algebra homomorphism to its classifying element. -/
theorem Functor.commHopfAlgCatOfCorepresentableByPointsMulEquiv_apply (A : CommAlgCat.{u} R)
    (x : WithConv (F.commHopfAlgCatOfCorepresentableBy e →ₐ[R] A)) :
    F.commHopfAlgCatOfCorepresentableByPointsMulEquiv e A x =
      e.homEquiv (CommAlgCat.ofHom
        (x.ofConv.comp (F.commHopfAlgCatOfCorepresentableByAlgEquiv e).symm.toAlgHom)) := by
  rw [commHopfAlgCatOfCorepresentableByPointsMulEquiv]
  refine (MulEquiv.trans_apply _ _ x).trans ?_
  rw [grpObjPointsMulEquiv_symm_apply]
  -- `Functor.RepresentableBy.homEquiv'` is by definition `homEquiv` read in the concrete
  -- category of groups, so the second step applies up to that unfolding.
  exact (Functor.RepresentableBy.homMulEquiv_apply
    (F := unopUnop (CommAlgCat.{u} R) ⋙ F) e.unopUnop _).trans (e.unopUnop_homEquiv_apply _)

/-- The inverse of the points isomorphism sends an element of `F(A)` to the algebra
homomorphism it classifies. -/
theorem Functor.ofConv_commHopfAlgCatOfCorepresentableByPointsMulEquiv_symm_apply
    (A : CommAlgCat.{u} R) (y : F.obj A) :
    ((F.commHopfAlgCatOfCorepresentableByPointsMulEquiv e A).symm y).ofConv =
      (e.homEquiv.symm y).hom.comp (F.commHopfAlgCatOfCorepresentableByAlgEquiv e).toAlgHom := by
  have h : (F.commHopfAlgCatOfCorepresentableByPointsMulEquiv e A).symm y = toConv
      ((e.homEquiv.symm y).hom.comp (F.commHopfAlgCatOfCorepresentableByAlgEquiv e).toAlgHom) := by
    rw [MulEquiv.symm_apply_eq, commHopfAlgCatOfCorepresentableByPointsMulEquiv_apply]
    simp [AlgHom.comp_assoc]
  rw [h, ofConv_toConv]

/-- The points isomorphisms are natural in the value algebra. -/
theorem Functor.map_commHopfAlgCatOfCorepresentableByPointsMulEquiv {A B : CommAlgCat.{u} R}
    (φ : A ⟶ B) (x : WithConv (F.commHopfAlgCatOfCorepresentableBy e →ₐ[R] A)) :
    F.map φ (F.commHopfAlgCatOfCorepresentableByPointsMulEquiv e A x) =
      F.commHopfAlgCatOfCorepresentableByPointsMulEquiv e B (AlgHom.mapValue φ.hom x) := by
  rw [commHopfAlgCatOfCorepresentableByPointsMulEquiv_apply,
    commHopfAlgCatOfCorepresentableByPointsMulEquiv_apply, AlgHom.mapValue_apply, ofConv_toConv,
    AlgHom.comp_assoc]
  exact (e.homEquiv_comp φ _).symm

/-- The functor of points of the Hopf algebra of a corepresentable group functor is that
functor, through the points isomorphisms
`CategoryTheory.Functor.commHopfAlgCatOfCorepresentableByPointsMulEquiv`. -/
noncomputable def Functor.commHopfAlgCatOfCorepresentableByPointsIso :
    TauCeti.HopfAlgebra.pointsFunctor (R := R) (H := F.commHopfAlgCatOfCorepresentableBy e) ≅ F :=
  NatIso.ofComponents
    (fun A ↦ (F.commHopfAlgCatOfCorepresentableByPointsMulEquiv e A).toGrpIso)
    fun {A B} φ ↦ by
      ext x
      exact ((congrArg (F.commHopfAlgCatOfCorepresentableByPointsMulEquiv e B)
        (TauCeti.HopfAlgebra.pointsFunctor_map_eq_mapValue φ x)).trans
          (F.map_commHopfAlgCatOfCorepresentableByPointsMulEquiv e φ x).symm)

/-- The components of the isomorphism of functors of points are the points isomorphisms. -/
@[simp]
theorem Functor.commHopfAlgCatOfCorepresentableByPointsIso_hom_app_apply (A : CommAlgCat.{u} R)
    (x : WithConv (F.commHopfAlgCatOfCorepresentableBy e →ₐ[R] A)) :
    (F.commHopfAlgCatOfCorepresentableByPointsIso e).hom.app A x =
      F.commHopfAlgCatOfCorepresentableByPointsMulEquiv e A x :=
  (rfl)

/-- The components of the inverse isomorphism of functors of points are the inverse points
isomorphisms. -/
@[simp]
theorem Functor.commHopfAlgCatOfCorepresentableByPointsIso_inv_app_apply (A : CommAlgCat.{u} R)
    (y : F.obj A) :
    (F.commHopfAlgCatOfCorepresentableByPointsIso e).inv.app A y =
      (F.commHopfAlgCatOfCorepresentableByPointsMulEquiv e A).symm y :=
  (rfl)

variable {F e} {K : _root_.CommHopfAlgCat.{u} R}

/-- The morphism of Hopf algebras from `K` induced by a natural transformation `β` of group
functors from a corepresentable group functor `F` to the functor of points of `K`. On points it
is `β` (`CategoryTheory.NatTrans.mapDomain_homToCommHopfAlgCatOfCorepresentableBy`). -/
noncomputable def NatTrans.homToCommHopfAlgCatOfCorepresentableBy
    (β : F ⟶ TauCeti.HopfAlgebra.pointsFunctor (R := R) (H := K)) :
    K ⟶ F.commHopfAlgCatOfCorepresentableBy e :=
  homOfPointsMap ((F.commHopfAlgCatOfCorepresentableByPointsIso e).hom ≫ β)

/-- On points, `CategoryTheory.NatTrans.homToCommHopfAlgCatOfCorepresentableBy β` is `β`. -/
theorem NatTrans.mapDomain_homToCommHopfAlgCatOfCorepresentableBy
    (β : F ⟶ TauCeti.HopfAlgebra.pointsFunctor (R := R) (H := K)) (A : CommAlgCat.{u} R)
    (x : WithConv (F.commHopfAlgCatOfCorepresentableBy e →ₐ[R] A)) :
    BialgHom.mapDomain (β.homToCommHopfAlgCatOfCorepresentableBy (e := e)).hom x =
      β.app A (F.commHopfAlgCatOfCorepresentableByPointsMulEquiv e A x) :=
  congrArg (fun τ ↦ τ.app A x) (mapPointsFunctor_homOfPointsMap
    ((F.commHopfAlgCatOfCorepresentableByPointsIso e).hom ≫ β))

/-- The morphism of Hopf algebras to `K` induced by a natural transformation `α` of group
functors from the functor of points of `K` to a corepresentable group functor `F`. On points it
is `α` (`CategoryTheory.NatTrans.mapDomain_homFromCommHopfAlgCatOfCorepresentableBy`). -/
noncomputable def NatTrans.homFromCommHopfAlgCatOfCorepresentableBy
    (α : TauCeti.HopfAlgebra.pointsFunctor (R := R) (H := K) ⟶ F) :
    F.commHopfAlgCatOfCorepresentableBy e ⟶ K :=
  homOfPointsMap (α ≫ (F.commHopfAlgCatOfCorepresentableByPointsIso e).inv)

/-- On points, `CategoryTheory.NatTrans.homFromCommHopfAlgCatOfCorepresentableBy α` is `α`,
read through the points isomorphism. -/
theorem NatTrans.mapDomain_homFromCommHopfAlgCatOfCorepresentableBy
    (α : TauCeti.HopfAlgebra.pointsFunctor (R := R) (H := K) ⟶ F) (A : CommAlgCat.{u} R)
    (x : WithConv (K →ₐ[R] A)) :
    BialgHom.mapDomain (α.homFromCommHopfAlgCatOfCorepresentableBy (e := e)).hom x =
      (F.commHopfAlgCatOfCorepresentableByPointsMulEquiv e A).symm (α.app A x) :=
  congrArg (fun τ ↦ τ.app A x) (mapPointsFunctor_homOfPointsMap
    (α ≫ (F.commHopfAlgCatOfCorepresentableByPointsIso e).inv))

end CategoryTheory
