/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- The ambient root subgroup supplies the matrix calculation and the named `GLₙ` presentation.
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Subgroup
-- The special-linear scheme supplies the group scheme, inclusion, and scheme points.
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Scheme
public import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.Basic
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Unipotent

/-!
# The root subgroups of the special linear group

For distinct indices `i ≠ j`, the elementary matrices

`xᵢⱼ(c) = 1 + c Eᵢⱼ`

have determinant one. This file promotes them to a morphism of affine group schemes

`xᵢⱼ : 𝔾ₐ → SLₙ`

over an arbitrary commutative base ring. The construction first forms the natural homomorphism
on algebra-valued points using Mathlib's `Matrix.SpecialLinearGroup.transvection`. Full
faithfulness of the functor of points then recovers the coordinate Hopf-algebra morphism
`O(SLₙ) → O(𝔾ₐ)`, and relative spectrum gives the group-scheme morphism.

The resulting morphism is not merely another presentation of the already constructed
general-linear root subgroup. Its composite with the determinant-kernel inclusion is proved to
be `TauCeti.GeneralLinear.rootSubgroup`. Thus the construction records scheme-theoretically that
the type-A root subgroup lands in determinant one, over every base ring.

## Main definitions

* `TauCeti.SpecialLinear.rootSubgroupPoints`: the homomorphism on algebra-valued points.
* `TauCeti.SpecialLinear.rootSubgroupPointsMap`: the natural transformation on Hopf-points
  functors.
* `TauCeti.SpecialLinear.rootSubgroupCoordinateMap`: the coordinate morphism
  `O(SLₙ) → O(𝔾ₐ)`.
* `TauCeti.SpecialLinear.rootSubgroup`: the affine group-scheme morphism `𝔾ₐ → SLₙ`.

## Main results

* `TauCeti.SpecialLinear.pointsMulEquiv_rootSubgroupPoints`: under the special-linear point
  equivalence, the root subgroup point is the elementary transvection of its additive parameter.
* `TauCeti.SpecialLinear.mapDomain_rootSubgroupCoordinateMap`: precomposition by the coordinate
  map on points.
* `TauCeti.SpecialLinear.pointsMulEquiv_mapDomain_rootSubgroupCoordinateMap`: the same for the
  coordinate morphism.
* `TauCeti.SpecialLinear.rootSubgroupPoints_injective`: the root subgroup is injective on points.
* `TauCeti.SpecialLinear.mapValue_rootSubgroupPoints`: the root subgroup on points is natural in the
  value algebra.
* `TauCeti.SpecialLinear.isUnipotentPoint_rootSubgroupPoints`: the points of a root subgroup are
  unipotent.
* `TauCeti.SpecialLinear.coordinateMap_comp_rootSubgroupCoordinateMap`: the coordinate-level
  factorization of the general-linear root subgroup.
* `TauCeti.SpecialLinear.schemePointsMulEquiv_rootSubgroup`: the root subgroup is the elementary
  transvection on scheme-valued points.
* `TauCeti.SpecialLinear.rootSubgroup_comp_groupSchemeι`: the corresponding factorization of group
  schemes.

## References

* J. S. Milne, *Algebraic Groups* (2017), §21.
* R. W. Carter, *Simple Groups of Lie Type* (1972), §11.3.
-/

public section

open AlgebraicGeometry CategoryTheory WithConv
open scoped CategoryTheory.MonObj

namespace TauCeti

namespace SpecialLinear

universe u w x

variable {R : Type u} [CommRing R] {N : ℕ} {i j : Fin N}

section Points

variable {A : Type w} [CommRing A] [Algebra R A]
variable {B : Type x} [CommRing B] [Algebra R B]

/-- The root subgroup homomorphism on `A`-points, sending the additive parameter to its
determinant-one elementary matrix. -/
noncomputable def rootSubgroupPoints (hij : i ≠ j) :
    WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A) →*
      WithConv (coordinateHopfAlgebra R N →ₐ[R] A) :=
  ((pointsMulEquiv (R := R) (A := A) N).symm.toMonoidHom.comp
    ((Matrix.SpecialLinearGroup.transvectionHom hij).comp
      (AdditiveGroup.gaPointsMulEquiv (R := R) (A := A)).toMonoidHom))

/-- Under the special-linear point equivalence, the root subgroup point is the elementary
transvection of its additive parameter. -/
@[simp]
theorem pointsMulEquiv_rootSubgroupPoints (hij : i ≠ j)
    (f : WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A)) :
    pointsMulEquiv (R := R) (A := A) N (rootSubgroupPoints hij f) =
      Matrix.SpecialLinearGroup.transvection hij
        (Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := R) (A := A) f)) := by
  rw [rootSubgroupPoints]
  simp

/-- The point of `SLₙ` given by a transvection is the root subgroup point of its parameter. -/
theorem pointsMulEquiv_symm_transvection (hij : i ≠ j) (c : A) :
    (pointsMulEquiv (R := R) (A := A) N).symm (Matrix.SpecialLinearGroup.transvection hij c) =
      rootSubgroupPoints hij ((AdditiveGroup.gaPointsMulEquiv (R := R)).symm (.ofAdd c)) := by
  rw [MulEquiv.symm_apply_eq, pointsMulEquiv_rootSubgroupPoints, MulEquiv.apply_symm_apply,
    toAdd_ofAdd]

/-- The special-linear root subgroup is a monomorphism on algebra-valued points. -/
theorem rootSubgroupPoints_injective (hij : i ≠ j) :
    Function.Injective (rootSubgroupPoints (R := R) (A := A) hij) := by
  intro f g h
  have hSL := congrArg (pointsMulEquiv (R := R) (A := A) N) h
  rw [pointsMulEquiv_rootSubgroupPoints, pointsMulEquiv_rootSubgroupPoints] at hSL
  have hparam := Matrix.SpecialLinearGroup.transvection_injective hij hSL
  apply (AdditiveGroup.gaPointsMulEquiv (R := R) (A := A)).injective
  exact Multiplicative.toAdd.injective hparam

/-- The special-linear root subgroup on points is natural in the value algebra. -/
theorem mapValue_rootSubgroupPoints (φ : A →ₐ[R] B) (hij : i ≠ j)
    (f : WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A)) :
    AlgHom.mapValue (H := coordinateHopfAlgebra R N) φ (rootSubgroupPoints hij f) =
      rootSubgroupPoints hij
        (AlgHom.mapValue (H := AdditiveGroup.coordinateHopfAlgebra R) φ f) := by
  apply (pointsMulEquiv (R := R) (A := B) N).injective
  rw [pointsMulEquiv_mapValue,
    pointsMulEquiv_rootSubgroupPoints,
    pointsMulEquiv_rootSubgroupPoints, Matrix.SpecialLinearGroup.map_transvection,
    AdditiveGroup.toAdd_gaPointsMulEquiv_mapValue]
  rfl

end Points

section Functor

/-- The natural transformation on group-valued points whose components are the special-linear
root subgroup homomorphisms. -/
noncomputable def rootSubgroupPointsMap (hij : i ≠ j) :
    HopfAlgebra.pointsFunctor (R := R) (H := AdditiveGroup.coordinateHopfAlgebra R) ⟶
      HopfAlgebra.pointsFunctor (R := R) (H := coordinateHopfAlgebra R N) where
  app A := GrpCat.ofHom (rootSubgroupPoints (A := A) hij)
  naturality _ _ φ := by
    ext f
    exact (mapValue_rootSubgroupPoints φ.hom hij f).symm

/-- The component of the natural points map at a value algebra is the special-linear root
subgroup homomorphism. -/
@[simp]
theorem rootSubgroupPointsMap_app (hij : i ≠ j) (A : CommAlgCat.{w} R) :
    (rootSubgroupPointsMap (R := R) (N := N) hij).app A =
      GrpCat.ofHom (rootSubgroupPoints hij) :=
  (rfl)

end Functor

section Scheme

/-- The coordinate morphism of the special-linear root subgroup, recovered from its natural
action on points. -/
noncomputable def rootSubgroupCoordinateMap (hij : i ≠ j) :
    coordinateHopfAlgebra R N ⟶ AdditiveGroup.coordinateHopfAlgebra R :=
  CommHopfAlgCat.homOfPointsMap (rootSubgroupPointsMap.{u, u} (R := R) (N := N) hij)

/-- Precomposition by the coordinate morphism is the constructed natural map on points. -/
theorem mapPointsFunctor_rootSubgroupCoordinateMap (hij : i ≠ j) :
    (CommHopfAlgCat.Hom.mapPointsFunctor.{u, u, u}
      (rootSubgroupCoordinateMap (R := R) (N := N) hij) :
      HopfAlgebra.pointsFunctor (R := R) (H := AdditiveGroup.coordinateHopfAlgebra R) ⟶
        HopfAlgebra.pointsFunctor (R := R) (H := coordinateHopfAlgebra R N)) =
      (rootSubgroupPointsMap.{u, u} hij :
        HopfAlgebra.pointsFunctor (R := R) (H := AdditiveGroup.coordinateHopfAlgebra R) ⟶
          HopfAlgebra.pointsFunctor (R := R) (H := coordinateHopfAlgebra R N)) :=
  CommHopfAlgCat.mapPointsFunctor_homOfPointsMap _

/-- Over any value-algebra universe, the coordinate morphism induces the previously constructed
special-linear root subgroup map. -/
@[simp]
theorem mapPointsFunctor_rootSubgroupCoordinateMap_app (hij : i ≠ j)
    (A : CommAlgCat.{w} R)
    (f : HopfAlgebra.points (R := R) (H := AdditiveGroup.coordinateHopfAlgebra R) A) :
    (CommHopfAlgCat.Hom.mapPointsFunctor
      (rootSubgroupCoordinateMap (R := R) (N := N) hij)).app A f =
      rootSubgroupPoints hij f := by
  rw [rootSubgroupCoordinateMap, CommHopfAlgCat.mapPointsFunctor_homOfPointsMap_app,
    rootSubgroupPointsMap_app]
  -- Applying `GrpCat.ofHom (rootSubgroupPoints hij)` is applying `rootSubgroupPoints hij`;
  -- `GrpCat.ofHom_apply` does not fire because the source is spelled `pointsFunctor.obj`.
  refine (mapValue_rootSubgroupPoints f.ofConv hij _).trans ?_
  rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_id, toConv_ofConv]

/-- Precomposition by the root-subgroup coordinate map of `SLₙ` sends a point of `𝔾ₐ` to the
corresponding point of the root subgroup. -/
@[simp]
theorem mapDomain_rootSubgroupCoordinateMap (hij : i ≠ j) {A : Type w}
    [CommRing A] [Algebra R A] :
    BialgHom.mapDomain (rootSubgroupCoordinateMap (R := R) hij).hom =
      rootSubgroupPoints (A := A) hij := by
  refine MonoidHom.ext fun f ↦ ?_
  exact (CommHopfAlgCat.mapDomain_eq_pointsFunctor_map
    (rootSubgroupCoordinateMap (R := R) hij) (.of R A) f).trans
      (mapPointsFunctor_rootSubgroupCoordinateMap_app hij (.of R A) f)

/-- **The points of a root subgroup of `SLₙ` are unipotent.** -/
theorem isUnipotentPoint_rootSubgroupPoints (hij : i ≠ j) {A : Type w} [CommRing A] [Algebra R A]
    (f : WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A)) :
    HopfAlgebra.IsUnipotentPoint (rootSubgroupPoints (N := N) hij f) := by
  rw [← mapDomain_rootSubgroupCoordinateMap]
  exact (AdditiveGroup.isUnipotentPoint R f).mapDomain _

/-- On points, the coordinate morphism of a root subgroup sends the parameter `a` to the elementary
transvection `1 + a Eᵢⱼ`. -/
-- `simp↓`: `simp` would otherwise first rewrite the argument by `BialgHom.mapDomain_apply`.
@[simp↓]
theorem pointsMulEquiv_mapDomain_rootSubgroupCoordinateMap (hij : i ≠ j) {A : Type w} [CommRing A]
    [Algebra R A] (a : A) :
    pointsMulEquiv (R := R) (A := A) N ((rootSubgroupCoordinateMap (R := R) hij).hom.mapDomain
      (AdditiveGroup.gaPointsMulEquiv.symm (.ofAdd a))) =
        Matrix.SpecialLinearGroup.transvection hij a := by
  have h := mapPointsFunctor_rootSubgroupCoordinateMap_app (R := R) hij (CommAlgCat.of R A)
    (AdditiveGroup.gaPointsMulEquiv.symm (.ofAdd a))
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply] at h
  rw [BialgHom.mapDomain_apply, h, pointsMulEquiv_rootSubgroupPoints, MulEquiv.apply_symm_apply,
    toAdd_ofAdd]

/-- The quotient coordinate map followed by the special-linear root coordinate map is the
general-linear root coordinate map. -/
@[simp]
theorem coordinateMap_comp_rootSubgroupCoordinateMap (hij : i ≠ j) :
    coordinateMap R N ≫ rootSubgroupCoordinateMap hij =
      GeneralLinear.rootSubgroupCoordinateMap hij := by
  apply Quiver.Hom.op_inj
  apply (CommHopfAlgCat.pointsFunctor.{u, u, u} (R := R)).map_injective
  rw [op_comp, Functor.map_comp, CommHopfAlgCat.pointsFunctor_map,
    CommHopfAlgCat.pointsFunctor_map, CommHopfAlgCat.pointsFunctor_map]
  -- Mapping an opposite composite through `pointsFunctor` leaves the same natural
  -- transformation behind several category and opposite wrappers. There is no API lemma exposing
  -- that elaborated type, so restate it using the public `CommHopfAlgCat.Hom.mapPointsFunctor`
  -- name before rewriting.
  change CommHopfAlgCat.Hom.mapPointsFunctor
      (rootSubgroupCoordinateMap (R := R) (N := N) hij) ≫
        CommHopfAlgCat.Hom.mapPointsFunctor (coordinateMap R N) =
    CommHopfAlgCat.Hom.mapPointsFunctor
      (GeneralLinear.rootSubgroupCoordinateMap (R := R) (N := N) hij)
  rw [mapPointsFunctor_rootSubgroupCoordinateMap,
    GeneralLinear.mapPointsFunctor_rootSubgroupCoordinateMap]
  ext A f
  rw [NatTrans.comp_app, rootSubgroupPointsMap_app,
    GeneralLinear.rootSubgroupPointsMap_app]
  -- Components of the rewritten natural transformations are still displayed through bundled
  -- categorical coercions; expose their pointwise maps to use the point-equivalence API.
  change (CommHopfAlgCat.Hom.mapPointsFunctor (coordinateMap R N)).app A
      (rootSubgroupPoints hij f) = GeneralLinear.rootSubgroupPoints hij f
  apply (GeneralLinear.pointsMulEquiv (R := R) (A := A) N).injective
  -- `coordinateMap` is the quotient map by definition, but the point-map and quotient-point APIs
  -- have no comparison theorem whose left side matches this bundled component. Name the quotient
  -- point explicitly so `pointsMulEquiv_toGL` applies.
  change GeneralLinear.pointsMulEquiv (R := R) (A := A) N
      (CommHopfAlgCat.quotientPointsHom
        (GeneralLinear.coordinateHopfAlgebra R N) (definingHopfIdeal R N) A
        (rootSubgroupPoints hij f)) = _
  rw [pointsMulEquiv_toGL]
  have hSL := pointsMulEquiv_rootSubgroupPoints
    (R := R) (A := A) hij f
  have hGL := GeneralLinear.pointsMulEquiv_rootSubgroupPoints
    (R := R) (A := A) hij f
  rw [hSL, hGL]
  apply Matrix.GeneralLinearGroup.ext
  intro a b
  rw [coe_transvectionUnit]
  rfl

/-- The special-linear root-subgroup coordinate morphism is surjective over any commutative
base ring. -/
theorem rootSubgroupCoordinateMap_surjective (hij : i ≠ j) :
    Function.Surjective (rootSubgroupCoordinateMap (R := R) hij).hom := by
  have h := GeneralLinear.rootSubgroupCoordinateMap_surjective (R := R) hij
  rw [← coordinateMap_comp_rootSubgroupCoordinateMap hij,
    _root_.CommHopfAlgCat.hom_comp, BialgHom.coe_comp] at h
  exact h.of_comp

/-- **The root subgroup of `SLₙ` attached to `εᵢ - εⱼ`**, as a morphism of affine group
schemes over the base ring. -/
noncomputable def rootSubgroup (hij : i ≠ j) :
    AdditiveGroup.groupScheme R ⟶ groupScheme R N :=
  eqToHom (AdditiveGroup.groupScheme_def R) ≫
    (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map
      (rootSubgroupCoordinateMap hij).op ≫
    eqToHom (groupScheme_def R N).symm

/-- The root subgroup is relative spectrum applied contravariantly to its coordinate
Hopf-algebra morphism, transported across the named presentations of `𝔾ₐ` and `SLₙ`. -/
theorem rootSubgroup_def (hij : i ≠ j) :
    rootSubgroup (R := R) (N := N) hij =
      eqToHom (AdditiveGroup.groupScheme_def R) ≫
        (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map
          (rootSubgroupCoordinateMap hij).op ≫
        eqToHom (groupScheme_def R N).symm := by
  unfold rootSubgroup
  rfl

section SchemePoints

variable (A : Type u) [CommRing A] [Algebra R A]

private lemma groupSchemePointMulEquiv_comp_rootSubgroup (hij : i ≠ j)
    (q : WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A)) :
    AdditiveGroup.groupSchemePointMulEquiv A q ≫ (rootSubgroup hij).hom.hom =
      groupSchemePointMulEquiv N A (rootSubgroupPoints hij q) := by
  rw [rootSubgroup_def,
    ← mapPointsFunctor_rootSubgroupCoordinateMap_app hij (CommAlgCat.of R A) q]
  exact CommHopfAlgCat.pointMulEquivOfPresentation_mapDomain
    (R := R) A (groupScheme_def R N) (AdditiveGroup.groupScheme_def R)
      (groupSchemePointMulEquiv N A) (AdditiveGroup.groupSchemePointMulEquiv A)
      (groupSchemePointMulEquiv_apply_left N A)
      (AdditiveGroup.groupSchemePointMulEquiv_apply_left A)
      (rootSubgroupCoordinateMap hij) q

/-- **The root subgroup on scheme-valued points**: composing an `A`-point of `𝔾ₐ` with the
special-linear root subgroup gives the determinant-one transvection of its additive parameter. -/
@[simp]
theorem schemePointsMulEquiv_rootSubgroup (hij : i ≠ j)
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶
      (AdditiveGroup.groupScheme R).X) :
    schemePointsMulEquiv N A (p ≫ (rootSubgroup hij).hom.hom) =
      Matrix.SpecialLinearGroup.transvection hij
        (Multiplicative.toAdd (AdditiveGroup.schemePointsMulEquiv A p)) := by
  obtain ⟨q, rfl⟩ := (AdditiveGroup.groupSchemePointMulEquiv A).surjective p
  rw [groupSchemePointMulEquiv_comp_rootSubgroup,
    schemePointsMulEquiv_groupSchemePointMulEquiv,
    pointsMulEquiv_rootSubgroupPoints,
    AdditiveGroup.schemePointsMulEquiv_groupSchemePointMulEquiv]

end SchemePoints

/-- The special-linear root subgroup followed by the determinant-kernel inclusion is the
general-linear root subgroup. -/
@[simp]
theorem rootSubgroup_comp_groupSchemeι (hij : i ≠ j) :
    rootSubgroup (R := R) (N := N) hij ≫ groupSchemeι R N =
      GeneralLinear.rootSubgroup (R := R) (N := N) hij := by
  rw [rootSubgroup_def, groupSchemeι_def, GeneralLinear.rootSubgroup_def]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [CommHopfAlgCat.kernelSpecι_def, CommHopfAlgCat.quotientSpecι_def]
  rw [← Category.assoc
    ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map
      (rootSubgroupCoordinateMap hij).op)
    ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map (coordinateMap R N).op)
    (eqToHom (GeneralLinear.groupScheme_def R N).symm)]
  rw [← Functor.map_comp, ← op_comp, coordinateMap_comp_rootSubgroupCoordinateMap]

end Scheme

end SpecialLinear

end TauCeti
