/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- The general-linear root subgroups, which the long-root composites with `Sp₂ₘ → GL₂ₘ` recover.
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Subgroup
-- The symplectic scheme and its point equivalence identify the target of the root maps.
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Scheme
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Lie

/-!
# Root subgroups of the symplectic group

For `i : Fin m`, the elementary matrices

```text
x_{2eᵢ}(c)  = 1 + c E_{i,m+i},
x_{-2eᵢ}(c) = 1 + c E_{m+i,i}
```

preserve the standard alternating form. For distinct `i,j`, products of two commuting elementary
matrices similarly give the short roots `eᵢ-eⱼ`, `eᵢ+eⱼ`, and `-eᵢ-eⱼ`. This file promotes all
five families to affine group-scheme morphisms `𝔾ₐ → Sp₂ₘ` over an arbitrary commutative base
ring.

The construction first selects the matrix homomorphism through
`TauCeti.GLSymplecticFin.RootSubgroupIndex`. One shared pipeline constructs its natural map on
algebra-valued points, recovers the coordinate Hopf-algebra morphism by full faithfulness of the
functor of points, and applies relative spectrum. The long-root composites with the closed immersion
`Sp₂ₘ → GL₂ₘ` are proved to be the corresponding general-linear root subgroups. Thus the
factorization through the symplectic equations is recorded scheme-theoretically, over every base.

## Main definitions

* `TauCeti.Symplectic.rootSubgroupPoints`, `TauCeti.Symplectic.rootSubgroupPointsMap`,
  `TauCeti.Symplectic.rootSubgroupCoordinateMap` and `TauCeti.Symplectic.rootSubgroup`: the shared
  pipeline for a root index, on points, as a natural transformation, on coordinate Hopf algebras,
  and as an affine group-scheme morphism.
* `TauCeti.Symplectic.mapValue_rootSubgroupPoints_parameter`: specialization of a root point
  along a homomorphism of value algebras, in terms of its matrix parameter.
* `TauCeti.Symplectic.positiveLongRootSubgroupPoints` and
  `TauCeti.Symplectic.negativeLongRootSubgroupPoints`: the homomorphisms on algebra-valued points.
* `TauCeti.Symplectic.positiveLongRootSubgroupCoordinateMap` and
  `TauCeti.Symplectic.negativeLongRootSubgroupCoordinateMap`: their coordinate morphisms.
* `TauCeti.Symplectic.positiveLongRootSubgroup` and
  `TauCeti.Symplectic.negativeLongRootSubgroup`: the affine group-scheme morphisms.
* `TauCeti.Symplectic.shortRootSubgroup`: the affine group-scheme morphism for any short root.
* `TauCeti.Symplectic.schemePointsMulEquiv_rootSubgroup`: the root subgroup's action on
  scheme-valued points.

## References

* J. S. Milne, *Algebraic Groups* (2017), §21 and §24.6.
* R. W. Carter, *Simple Groups of Lie Type* (1972), §11.3.
* J. E. Humphreys, *Linear Algebraic Groups* (1975), §26.3.
* The scheme-points root-subgroup construction follows the formal template in
  `TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Subgroup`.
-/

public section

open AlgebraicGeometry CategoryTheory WithConv
open scoped CategoryTheory.MonObj

namespace TauCeti.Symplectic

universe u v w

variable {R : Type u} [CommRing R] {m : ℕ} {i j : Fin m}

section Points

variable {A : Type w} [CommRing A] [Algebra R A]
variable {B : Type v} [CommRing B] [Algebra R B]

/-- The homomorphism on `A`-valued points selected by a symplectic root index. -/
noncomputable def rootSubgroupPoints (root : GLSymplecticFin.RootSubgroupIndex m) :
    WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A) →*
      WithConv (coordinateHopfAlgebra R m →ₐ[R] A) :=
  (pointsMulEquiv (R := R) (A := A) m).symm.toMonoidHom.comp
    (root.hom.comp (AdditiveGroup.gaPointsMulEquiv (R := R) (A := A)).toMonoidHom)

/-- Under the symplectic point equivalence, a root point is the selected matrix homomorphism. -/
@[simp↓]
theorem pointsMulEquiv_rootSubgroupPoints (root : GLSymplecticFin.RootSubgroupIndex m)
    (q : WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A)) :
    pointsMulEquiv (R := R) (A := A) m (rootSubgroupPoints root q) =
      root.hom (AdditiveGroup.gaPointsMulEquiv (R := R) (A := A) q) := by
  rw [rootSubgroupPoints]
  simp

/-- Every symplectic root subgroup is injective on algebra-valued points. -/
theorem rootSubgroupPoints_injective (root : GLSymplecticFin.RootSubgroupIndex m) :
    Function.Injective (rootSubgroupPoints (R := R) (A := A) root) :=
  (pointsMulEquiv (R := R) (A := A) m).symm.injective.comp <|
    root.hom_injective.comp
      (AdditiveGroup.gaPointsMulEquiv (R := R) (A := A)).injective

/-- Symplectic root point homomorphisms are natural in the value algebra. -/
theorem mapValue_rootSubgroupPoints (root : GLSymplecticFin.RootSubgroupIndex m)
    (φ : A →ₐ[R] B) (q : WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A)) :
    AlgHom.mapValue (H := coordinateHopfAlgebra R m) φ (rootSubgroupPoints root q) =
      rootSubgroupPoints root
        (AlgHom.mapValue (H := AdditiveGroup.coordinateHopfAlgebra R) φ q) := by
  apply (pointsMulEquiv (R := R) (A := B) m).injective
  rw [pointsMulEquiv_mapValue, pointsMulEquiv_rootSubgroupPoints,
    pointsMulEquiv_rootSubgroupPoints, GLSymplecticFin.RootSubgroupIndex.map_hom_apply]
  apply congrArg root.hom
  apply Multiplicative.toAdd.injective
  rw [toAdd_ofAdd, AdditiveGroup.toAdd_gaPointsMulEquiv_mapValue]
  rfl

/-- Mapping a root point with parameter `c` along a homomorphism of value algebras
specializes the selected root matrix at the image of `c`. -/
theorem mapValue_rootSubgroupPoints_parameter (root : GLSymplecticFin.RootSubgroupIndex m)
    (φ : A →ₐ[R] B) (c : A) :
    AlgHom.mapValue (H := coordinateHopfAlgebra R m) φ
      (rootSubgroupPoints root ((AdditiveGroup.gaPointsMulEquiv (R := R)).symm
        (Multiplicative.ofAdd c))) =
      (pointsMulEquiv (R := R) (A := B) m).symm (root.hom (Multiplicative.ofAdd (φ c))) := by
  rw [mapValue_rootSubgroupPoints, AdditiveGroup.mapValue_gaPointsMulEquiv_symm_apply]
  apply (pointsMulEquiv (R := R) (A := B) m).injective
  rw [pointsMulEquiv_rootSubgroupPoints, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply,
    toAdd_ofAdd]

/-- The positive long-root homomorphism on `A`-points, sending `c` to
`1 + c E_{i,m+i}` in `Sp₂ₘ(A)`. -/
noncomputable def positiveLongRootSubgroupPoints (i : Fin m) :
    WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A) →*
      WithConv (coordinateHopfAlgebra R m →ₐ[R] A) :=
  rootSubgroupPoints (.positiveLong i)

/-- The negative long-root homomorphism on `A`-points, sending `c` to
`1 + c E_{m+i,i}` in `Sp₂ₘ(A)`. -/
noncomputable def negativeLongRootSubgroupPoints (i : Fin m) :
    WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A) →*
      WithConv (coordinateHopfAlgebra R m →ₐ[R] A) :=
  rootSubgroupPoints (.negativeLong i)

/-- The short-root homomorphism on algebra-valued points. -/
noncomputable def shortRootSubgroupPoints (family : GLSymplecticFin.ShortRootFamily)
    (hij : i ≠ j) :
    WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A) →*
      WithConv (coordinateHopfAlgebra R m →ₐ[R] A) :=
  rootSubgroupPoints (.short family i j hij)

/-- Under the symplectic point equivalence, the positive long-root point is its elementary
transvection. -/
@[simp↓]
theorem pointsMulEquiv_positiveLongRootSubgroupPoints (i : Fin m)
    (f : WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A)) :
    pointsMulEquiv (R := R) (A := A) m (positiveLongRootSubgroupPoints i f) =
      GLSymplecticFin.positiveLongRootTransvectionUnit i
        (Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := R) (A := A) f)) := by
  rw [positiveLongRootSubgroupPoints, pointsMulEquiv_rootSubgroupPoints]
  rw [GLSymplecticFin.RootSubgroupIndex.hom_positiveLong,
    GLSymplecticFin.positiveLongRootTransvectionHom_apply]

/-- Under the symplectic point equivalence, the negative long-root point is its elementary
transvection. -/
@[simp↓]
theorem pointsMulEquiv_negativeLongRootSubgroupPoints (i : Fin m)
    (f : WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A)) :
    pointsMulEquiv (R := R) (A := A) m (negativeLongRootSubgroupPoints i f) =
      GLSymplecticFin.negativeLongRootTransvectionUnit i
        (Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := R) (A := A) f)) := by
  rw [negativeLongRootSubgroupPoints, pointsMulEquiv_rootSubgroupPoints]
  rw [GLSymplecticFin.RootSubgroupIndex.hom_negativeLong,
    GLSymplecticFin.negativeLongRootTransvectionHom_apply]

/-- Under the symplectic point equivalence, a short-root point is its paired elementary-matrix
one-parameter subgroup. -/
@[simp↓]
theorem pointsMulEquiv_shortRootSubgroupPoints
    (family : GLSymplecticFin.ShortRootFamily) (hij : i ≠ j)
    (q : WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A)) :
    pointsMulEquiv (R := R) (A := A) m (shortRootSubgroupPoints family hij q) =
      family.hom hij (AdditiveGroup.gaPointsMulEquiv (R := R) (A := A) q) := by
  rw [shortRootSubgroupPoints, pointsMulEquiv_rootSubgroupPoints]
  rw [GLSymplecticFin.RootSubgroupIndex.hom_short]

/-- The positive long-root subgroup is injective on algebra-valued points. -/
theorem positiveLongRootSubgroupPoints_injective (i : Fin m) :
    Function.Injective (positiveLongRootSubgroupPoints (R := R) (A := A) i) :=
  rootSubgroupPoints_injective (.positiveLong i)

/-- The negative long-root subgroup is injective on algebra-valued points. -/
theorem negativeLongRootSubgroupPoints_injective (i : Fin m) :
    Function.Injective (negativeLongRootSubgroupPoints (R := R) (A := A) i) :=
  rootSubgroupPoints_injective (.negativeLong i)

/-- A short-root subgroup is injective on points over every value algebra. -/
theorem shortRootSubgroupPoints_injective (family : GLSymplecticFin.ShortRootFamily)
    (hij : i ≠ j) :
    Function.Injective (shortRootSubgroupPoints (R := R) (A := A) family hij) :=
  rootSubgroupPoints_injective (.short family i j hij)

/-- The positive long-root subgroup on points is natural in the value algebra. -/
theorem mapValue_positiveLongRootSubgroupPoints (phi : A →ₐ[R] B) (i : Fin m)
    (f : WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A)) :
    AlgHom.mapValue (H := coordinateHopfAlgebra R m) phi
        (positiveLongRootSubgroupPoints i f) =
      positiveLongRootSubgroupPoints i
        (AlgHom.mapValue (H := AdditiveGroup.coordinateHopfAlgebra R) phi f) :=
  mapValue_rootSubgroupPoints (.positiveLong i) phi f

/-- The negative long-root subgroup on points is natural in the value algebra. -/
theorem mapValue_negativeLongRootSubgroupPoints (phi : A →ₐ[R] B) (i : Fin m)
    (f : WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A)) :
    AlgHom.mapValue (H := coordinateHopfAlgebra R m) phi
        (negativeLongRootSubgroupPoints i f) =
      negativeLongRootSubgroupPoints i
        (AlgHom.mapValue (H := AdditiveGroup.coordinateHopfAlgebra R) phi f) :=
  mapValue_rootSubgroupPoints (.negativeLong i) phi f

/-- Short-root point homomorphisms are natural in the value algebra. -/
theorem mapValue_shortRootSubgroupPoints (family : GLSymplecticFin.ShortRootFamily)
    (φ : A →ₐ[R] B) (hij : i ≠ j)
    (q : WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A)) :
    AlgHom.mapValue (H := coordinateHopfAlgebra R m) φ (shortRootSubgroupPoints family hij q) =
      shortRootSubgroupPoints family hij
        (AlgHom.mapValue (H := AdditiveGroup.coordinateHopfAlgebra R) φ q) :=
  mapValue_rootSubgroupPoints (.short family i j hij) φ q

end Points

section Functor

/-- The natural transformation of group-valued points selected by a symplectic root index. -/
noncomputable def rootSubgroupPointsMap (root : GLSymplecticFin.RootSubgroupIndex m) :
    HopfAlgebra.pointsFunctor (R := R) (H := AdditiveGroup.coordinateHopfAlgebra R) ⟶
      HopfAlgebra.pointsFunctor (R := R) (H := coordinateHopfAlgebra R m) where
  app A := GrpCat.ofHom (rootSubgroupPoints (A := A) root)
  naturality _ _ φ := by
    ext q
    exact (mapValue_rootSubgroupPoints root φ.hom q).symm

/-- The natural transformation of group-valued points for the positive long root `2eᵢ`. -/
noncomputable def positiveLongRootSubgroupPointsMap (i : Fin m) :
    HopfAlgebra.pointsFunctor (R := R) (H := AdditiveGroup.coordinateHopfAlgebra R) ⟶
      HopfAlgebra.pointsFunctor (R := R) (H := coordinateHopfAlgebra R m) :=
  rootSubgroupPointsMap (.positiveLong i)

/-- The natural transformation of group-valued points for the negative long root `-2eᵢ`. -/
noncomputable def negativeLongRootSubgroupPointsMap (i : Fin m) :
    HopfAlgebra.pointsFunctor (R := R) (H := AdditiveGroup.coordinateHopfAlgebra R) ⟶
      HopfAlgebra.pointsFunctor (R := R) (H := coordinateHopfAlgebra R m) :=
  rootSubgroupPointsMap (.negativeLong i)

/-- The natural transformation of group-valued points attached to a short root. -/
noncomputable def shortRootSubgroupPointsMap (family : GLSymplecticFin.ShortRootFamily)
    (hij : i ≠ j) :
    HopfAlgebra.pointsFunctor (R := R) (H := AdditiveGroup.coordinateHopfAlgebra R) ⟶
      HopfAlgebra.pointsFunctor (R := R) (H := coordinateHopfAlgebra R m) :=
  rootSubgroupPointsMap (.short family i j hij)

/-- A component of the generic root points map is the constructed point homomorphism. -/
@[simp]
theorem rootSubgroupPointsMap_app (root : GLSymplecticFin.RootSubgroupIndex m)
    (A : CommAlgCat.{w} R) :
    (rootSubgroupPointsMap (R := R) root).app A =
      GrpCat.ofHom (rootSubgroupPoints root) := by
  unfold rootSubgroupPointsMap
  rfl

/-- A component of the positive long-root natural transformation is the corresponding point
homomorphism. -/
@[simp]
theorem positiveLongRootSubgroupPointsMap_app (i : Fin m) (A : CommAlgCat.{w} R) :
    (positiveLongRootSubgroupPointsMap (R := R) i).app A =
      GrpCat.ofHom (positiveLongRootSubgroupPoints i) := by
  rw [positiveLongRootSubgroupPointsMap, positiveLongRootSubgroupPoints,
    rootSubgroupPointsMap_app]

/-- A component of the negative long-root natural transformation is the corresponding point
homomorphism. -/
@[simp]
theorem negativeLongRootSubgroupPointsMap_app (i : Fin m) (A : CommAlgCat.{w} R) :
    (negativeLongRootSubgroupPointsMap (R := R) i).app A =
      GrpCat.ofHom (negativeLongRootSubgroupPoints i) := by
  rw [negativeLongRootSubgroupPointsMap, negativeLongRootSubgroupPoints,
    rootSubgroupPointsMap_app]

/-- A component of the natural short-root points map is the constructed point homomorphism. -/
@[simp]
theorem shortRootSubgroupPointsMap_app (family : GLSymplecticFin.ShortRootFamily)
    (hij : i ≠ j) (A : CommAlgCat.{w} R) :
    (shortRootSubgroupPointsMap (R := R) family hij).app A =
      GrpCat.ofHom (shortRootSubgroupPoints family hij) := by
  rw [shortRootSubgroupPointsMap, shortRootSubgroupPoints, rootSubgroupPointsMap_app]

end Functor

section Scheme

/-- The coordinate Hopf-algebra morphism selected by a symplectic root index. -/
noncomputable def rootSubgroupCoordinateMap (root : GLSymplecticFin.RootSubgroupIndex m) :
    coordinateHopfAlgebra R m ⟶ AdditiveGroup.coordinateHopfAlgebra R :=
  CommHopfAlgCat.homOfPointsMap (rootSubgroupPointsMap.{u, u} (R := R) root)

/-- The coordinate morphism of the positive long-root subgroup, recovered from its natural
action on points. -/
noncomputable def positiveLongRootSubgroupCoordinateMap (i : Fin m) :
    coordinateHopfAlgebra R m ⟶ AdditiveGroup.coordinateHopfAlgebra R :=
  rootSubgroupCoordinateMap (.positiveLong i)

/-- The coordinate morphism of the negative long-root subgroup, recovered from its natural
action on points. -/
noncomputable def negativeLongRootSubgroupCoordinateMap (i : Fin m) :
    coordinateHopfAlgebra R m ⟶ AdditiveGroup.coordinateHopfAlgebra R :=
  rootSubgroupCoordinateMap (.negativeLong i)

/-- The coordinate Hopf-algebra morphism of a short-root subgroup. -/
noncomputable def shortRootSubgroupCoordinateMap (family : GLSymplecticFin.ShortRootFamily)
    (hij : i ≠ j) : coordinateHopfAlgebra R m ⟶ AdditiveGroup.coordinateHopfAlgebra R :=
  rootSubgroupCoordinateMap (.short family i j hij)

/-- Precomposition by a root coordinate morphism is its natural map on points. -/
theorem mapPointsFunctor_rootSubgroupCoordinateMap
    (root : GLSymplecticFin.RootSubgroupIndex m) :
    (CommHopfAlgCat.Hom.mapPointsFunctor.{u, u, u}
      (rootSubgroupCoordinateMap (R := R) root) :
      HopfAlgebra.pointsFunctor (R := R) (H := AdditiveGroup.coordinateHopfAlgebra R) ⟶
        HopfAlgebra.pointsFunctor (R := R) (H := coordinateHopfAlgebra R m)) =
      rootSubgroupPointsMap.{u, u} root :=
  CommHopfAlgCat.mapPointsFunctor_homOfPointsMap _

/-- Precomposition by the positive long-root coordinate morphism gives its natural point map. -/
theorem mapPointsFunctor_positiveLongRootSubgroupCoordinateMap (i : Fin m) :
    (CommHopfAlgCat.Hom.mapPointsFunctor.{u, u, u}
      (positiveLongRootSubgroupCoordinateMap (R := R) i) :
      HopfAlgebra.pointsFunctor (R := R) (H := AdditiveGroup.coordinateHopfAlgebra R) ⟶
        HopfAlgebra.pointsFunctor (R := R) (H := coordinateHopfAlgebra R m)) =
      positiveLongRootSubgroupPointsMap.{u, u} i := by
  rw [positiveLongRootSubgroupCoordinateMap, positiveLongRootSubgroupPointsMap,
    mapPointsFunctor_rootSubgroupCoordinateMap]

/-- Precomposition by the negative long-root coordinate morphism gives its natural point map. -/
theorem mapPointsFunctor_negativeLongRootSubgroupCoordinateMap (i : Fin m) :
    (CommHopfAlgCat.Hom.mapPointsFunctor.{u, u, u}
      (negativeLongRootSubgroupCoordinateMap (R := R) i) :
      HopfAlgebra.pointsFunctor (R := R) (H := AdditiveGroup.coordinateHopfAlgebra R) ⟶
        HopfAlgebra.pointsFunctor (R := R) (H := coordinateHopfAlgebra R m)) =
      negativeLongRootSubgroupPointsMap.{u, u} i := by
  rw [negativeLongRootSubgroupCoordinateMap, negativeLongRootSubgroupPointsMap,
    mapPointsFunctor_rootSubgroupCoordinateMap]

/-- Precomposition by the short-root coordinate morphism is its natural map on points. -/
theorem mapPointsFunctor_shortRootSubgroupCoordinateMap
    (family : GLSymplecticFin.ShortRootFamily) (hij : i ≠ j) :
    (CommHopfAlgCat.Hom.mapPointsFunctor.{u, u, u}
      (shortRootSubgroupCoordinateMap (R := R) family hij) :
      HopfAlgebra.pointsFunctor (R := R) (H := AdditiveGroup.coordinateHopfAlgebra R) ⟶
        HopfAlgebra.pointsFunctor (R := R) (H := coordinateHopfAlgebra R m)) =
      shortRootSubgroupPointsMap.{u, u} family hij := by
  rw [shortRootSubgroupCoordinateMap, shortRootSubgroupPointsMap,
    mapPointsFunctor_rootSubgroupCoordinateMap]

/-- Over any value-algebra universe, a root coordinate morphism induces the constructed
point map. -/
@[simp↓]
theorem mapPointsFunctor_rootSubgroupCoordinateMap_app
    (root : GLSymplecticFin.RootSubgroupIndex m) (A : CommAlgCat.{w} R)
    (q : HopfAlgebra.points (R := R) (H := AdditiveGroup.coordinateHopfAlgebra R) A) :
    (CommHopfAlgCat.Hom.mapPointsFunctor
      (rootSubgroupCoordinateMap (R := R) root)).app A q = rootSubgroupPoints root q := by
  rw [rootSubgroupCoordinateMap, CommHopfAlgCat.mapPointsFunctor_homOfPointsMap_app,
    rootSubgroupPointsMap_app]
  -- Applying `GrpCat.ofHom (rootSubgroupPoints root)` is applying `rootSubgroupPoints root`;
  -- `GrpCat.ofHom_apply` does not fire because the source is spelled `pointsFunctor.obj`.
  refine (mapValue_rootSubgroupPoints root q.ofConv _).trans ?_
  rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_id, toConv_ofConv]

/-- Over any value algebra, the positive coordinate morphism induces the constructed point
homomorphism. -/
@[simp↓]
theorem mapPointsFunctor_positiveLongRootSubgroupCoordinateMap_app (i : Fin m)
    (A : CommAlgCat.{w} R)
    (f : HopfAlgebra.points (R := R) (H := AdditiveGroup.coordinateHopfAlgebra R) A) :
    (CommHopfAlgCat.Hom.mapPointsFunctor
      (positiveLongRootSubgroupCoordinateMap (R := R) i)).app A f =
      positiveLongRootSubgroupPoints i f := by
  rw [positiveLongRootSubgroupCoordinateMap, positiveLongRootSubgroupPoints,
    mapPointsFunctor_rootSubgroupCoordinateMap_app]

/-- Over any value algebra, the negative coordinate morphism induces the constructed point
homomorphism. -/
@[simp↓]
theorem mapPointsFunctor_negativeLongRootSubgroupCoordinateMap_app (i : Fin m)
    (A : CommAlgCat.{w} R)
    (f : HopfAlgebra.points (R := R) (H := AdditiveGroup.coordinateHopfAlgebra R) A) :
    (CommHopfAlgCat.Hom.mapPointsFunctor
      (negativeLongRootSubgroupCoordinateMap (R := R) i)).app A f =
      negativeLongRootSubgroupPoints i f := by
  rw [negativeLongRootSubgroupCoordinateMap, negativeLongRootSubgroupPoints,
    mapPointsFunctor_rootSubgroupCoordinateMap_app]

/-- Over any value algebra, a short-root coordinate morphism induces its point homomorphism. -/
@[simp↓]
theorem mapPointsFunctor_shortRootSubgroupCoordinateMap_app
    (family : GLSymplecticFin.ShortRootFamily) (hij : i ≠ j) (A : CommAlgCat.{w} R)
    (q : HopfAlgebra.points (R := R) (H := AdditiveGroup.coordinateHopfAlgebra R) A) :
    (CommHopfAlgCat.Hom.mapPointsFunctor
      (shortRootSubgroupCoordinateMap (R := R) family hij)).app A q =
      shortRootSubgroupPoints family hij q := by
  rw [shortRootSubgroupCoordinateMap, shortRootSubgroupPoints,
    mapPointsFunctor_rootSubgroupCoordinateMap_app]

/-- A root coordinate morphism sends the generic symplectic matrix to the identity
plus its normalized linear term. Entries are indexed in paired coordinates. -/
@[simp↓]
theorem rootSubgroupCoordinateMap_apply_X (root : GLSymplecticFin.RootSubgroupIndex m)
    (a b : Fin m ⊕ Fin m) :
    (rootSubgroupCoordinateMap (R := R) root).hom
        ((coordinateMap R m).hom
          (GeneralLinear.coordinateHopfAlgebraAlgEquiv R (m + m)
            (GeneralLinear.coordinateRingMap R (m + m)
              (MvPolynomial.X (finSumFinEquiv a, finSumFinEquiv b))))) =
      (1 + root.tangentMatrix (SymmetricAlgebra.ι R R 1)) a b := by
  let A := AdditiveGroup.coordinateHopfAlgebra R
  let q : WithConv (A →ₐ[R] A) := toConv (AlgHom.id R A)
  have h := congrArg (fun p : WithConv (coordinateHopfAlgebra R m →ₐ[R] A) =>
    (GeneralLinear.pointsMulEquiv (m + m)
      (CommHopfAlgCat.quotientPointsHom
        (GeneralLinear.coordinateHopfAlgebra R (m + m)) (definingHopfIdeal R m)
        (CommAlgCat.of R A) p) : Matrix (Fin (m + m)) (Fin (m + m)) A)
      (finSumFinEquiv a) (finSumFinEquiv b))
    (mapPointsFunctor_rootSubgroupCoordinateMap_app root (CommAlgCat.of R A) q)
  rw [pointsMulEquiv_coe, pointsMulEquiv_rootSubgroupPoints,
    GeneralLinear.pointsMulEquiv_apply, GeneralLinear.pointToGeneralLinear_apply] at h
  erw [CommHopfAlgCat.quotientPointsHom_apply_apply,
    CommHopfAlgCat.Hom.mapPointsFunctor_app_apply_apply] at h
  -- Evaluate the universal identity point after the two coordinate morphisms.
  change (rootSubgroupCoordinateMap (R := R) root).hom
    ((CommHopfAlgCat.mkQuotient
      (GeneralLinear.coordinateHopfAlgebra R (m + m)) (definingHopfIdeal R m)).hom
      (GeneralLinear.coordinateHopfAlgebraAlgEquiv R (m + m)
        (GeneralLinear.coordinateRingMap R (m + m)
          (MvPolynomial.X (finSumFinEquiv a, finSumFinEquiv b))))) = _ at h
  have hm := congrFun (congrFun (root.hom_apply_matrix
    (AdditiveGroup.gaPointsMulEquiv (R := R) (A := A) q)) a) b
  simp only [Matrix.submatrix_apply] at hm
  have hc : (AdditiveGroup.gaPointsMulEquiv (R := R) (A := A) q).toAdd =
      SymmetricAlgebra.ι R R 1 := by
    rw [AdditiveGroup.toAdd_gaPointsMulEquiv]
    rfl
  rw [hc] at hm
  rw [coordinateMap_def]
  exact h.trans hm

/-- A symplectic root whose matrix homomorphism is a general-linear root transvection factors
that root's coordinate morphism through the symplectic quotient. -/
private theorem coordinateMap_comp_rootSubgroupCoordinateMap_of_hom
    (root : GLSymplecticFin.RootSubgroupIndex m) {a b : Fin (m + m)} (hab : a ≠ b)
    (hroot : ∀ (A : CommAlgCat.{u} R) (c : A),
      ((root.hom (R := A) (Multiplicative.ofAdd c) : GLSymplecticFin m A) : GL (Fin (m + m)) A) =
        transvectionUnit hab c) :
    coordinateMap R m ≫ rootSubgroupCoordinateMap root =
      GeneralLinear.rootSubgroupCoordinateMap hab := by
  apply Quiver.Hom.op_inj
  apply (CommHopfAlgCat.pointsFunctor.{u, u, u} (R := R)).map_injective
  rw [op_comp, Functor.map_comp, CommHopfAlgCat.pointsFunctor_map,
    CommHopfAlgCat.pointsFunctor_map, CommHopfAlgCat.pointsFunctor_map]
  -- Mapping an opposite composite reverses it; `change` only removes the functor and
  -- opposite-category wrappers left by the preceding public rewrite lemmas.
  change CommHopfAlgCat.Hom.mapPointsFunctor (rootSubgroupCoordinateMap (R := R) root) ≫
        CommHopfAlgCat.Hom.mapPointsFunctor (coordinateMap R m) =
    CommHopfAlgCat.Hom.mapPointsFunctor (GeneralLinear.rootSubgroupCoordinateMap (R := R) hab)
  rw [mapPointsFunctor_rootSubgroupCoordinateMap,
    GeneralLinear.mapPointsFunctor_rootSubgroupCoordinateMap]
  ext A f
  rw [NatTrans.comp_app, rootSubgroupPointsMap_app, GeneralLinear.rootSubgroupPointsMap_app]
  -- The component morphisms are `GrpCat.ofHom` wrappers; `change` exposes the point
  -- homomorphisms beneath them.
  change (CommHopfAlgCat.Hom.mapPointsFunctor (coordinateMap R m)).app A (rootSubgroupPoints root
    f) =
    GeneralLinear.rootSubgroupPoints hab f
  rw [ConstantForm.mapPointsFunctor_coordinateMap_app]
  apply (GeneralLinear.pointsMulEquiv (R := R) (A := A) (m + m)).injective
  rw [pointsMulEquiv_coe, pointsMulEquiv_rootSubgroupPoints,
    GeneralLinear.pointsMulEquiv_rootSubgroupPoints]
  exact hroot A _

/-- The positive long-root coordinate morphism factors the matching general-linear root
coordinate morphism through the symplectic quotient. -/
@[simp]
theorem coordinateMap_comp_positiveLongRootSubgroupCoordinateMap (i : Fin m) :
    coordinateMap R m ≫ positiveLongRootSubgroupCoordinateMap i =
      GeneralLinear.rootSubgroupCoordinateMap
        (Fin.finSumFinEquiv_inl_ne_inr i i) :=
  coordinateMap_comp_rootSubgroupCoordinateMap_of_hom (.positiveLong i) _ fun A c => by
    rw [GLSymplecticFin.RootSubgroupIndex.hom_positiveLong,
      GLSymplecticFin.positiveLongRootTransvectionHom_apply,
      GLSymplecticFin.coe_positiveLongRootTransvectionUnit, toAdd_ofAdd]

/-- The negative long-root coordinate morphism factors the matching general-linear root
coordinate morphism through the symplectic quotient. -/
@[simp]
theorem coordinateMap_comp_negativeLongRootSubgroupCoordinateMap (i : Fin m) :
    coordinateMap R m ≫ negativeLongRootSubgroupCoordinateMap i =
      GeneralLinear.rootSubgroupCoordinateMap
        (Fin.finSumFinEquiv_inr_ne_inl i i) :=
  coordinateMap_comp_rootSubgroupCoordinateMap_of_hom (.negativeLong i) _ fun A c => by
    rw [GLSymplecticFin.RootSubgroupIndex.hom_negativeLong,
      GLSymplecticFin.negativeLongRootTransvectionHom_apply,
      GLSymplecticFin.coe_negativeLongRootTransvectionUnit, toAdd_ofAdd]

/-- The affine group-scheme morphism selected by a symplectic root index. -/
noncomputable def rootSubgroup (root : GLSymplecticFin.RootSubgroupIndex m) :
    AdditiveGroup.groupScheme R ⟶ groupScheme R m :=
  eqToHom (AdditiveGroup.groupScheme_def R) ≫
    (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map
      (rootSubgroupCoordinateMap root).op ≫
    eqToHom (groupScheme_def R m).symm

/-- A root subgroup is relative spectrum applied to its coordinate morphism. -/
theorem rootSubgroup_def (root : GLSymplecticFin.RootSubgroupIndex m) :
    rootSubgroup (R := R) root =
      eqToHom (AdditiveGroup.groupScheme_def R) ≫
        (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map
          (rootSubgroupCoordinateMap root).op ≫
        eqToHom (groupScheme_def R m).symm := by
  unfold rootSubgroup
  rfl

section SchemePoints

variable (A : Type u) [CommRing A] [Algebra R A]

private lemma groupSchemePointMulEquiv_comp_rootSubgroup
    (root : GLSymplecticFin.RootSubgroupIndex m)
    (q : WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A)) :
    AdditiveGroup.groupSchemePointMulEquiv A q ≫ (rootSubgroup root).hom.hom =
      groupSchemePointMulEquiv m A (rootSubgroupPoints root q) := by
  rw [rootSubgroup_def,
    ← mapPointsFunctor_rootSubgroupCoordinateMap_app root (CommAlgCat.of R A) q]
  exact CommHopfAlgCat.pointMulEquivOfPresentation_mapDomain
    (R := R) A (groupScheme_def R m) (AdditiveGroup.groupScheme_def R)
      (groupSchemePointMulEquiv m A) (AdditiveGroup.groupSchemePointMulEquiv A)
      (groupSchemePointMulEquiv_apply_left m A)
      (AdditiveGroup.groupSchemePointMulEquiv_apply_left A)
      (rootSubgroupCoordinateMap root) q

/-- **A symplectic root subgroup on scheme-valued points** is its standard root matrix. -/
-- Not `@[simp]`: the reducible symplectic `groupScheme` target prevents this statement from being
-- in simp normal form.
theorem schemePointsMulEquiv_rootSubgroup
    (root : GLSymplecticFin.RootSubgroupIndex m)
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶
      (AdditiveGroup.groupScheme R).X) :
    schemePointsMulEquiv m A (p ≫ (rootSubgroup root).hom.hom) =
      root.hom (AdditiveGroup.schemePointsMulEquiv A p) := by
  obtain ⟨q, rfl⟩ := (AdditiveGroup.groupSchemePointMulEquiv A).surjective p
  rw [groupSchemePointMulEquiv_comp_rootSubgroup,
    schemePointsMulEquiv_groupSchemePointMulEquiv,
    pointsMulEquiv_rootSubgroupPoints,
    AdditiveGroup.schemePointsMulEquiv_groupSchemePointMulEquiv]

end SchemePoints

/-- **The positive long-root subgroup of `Sp₂ₘ` attached to `2eᵢ`**, as an affine
group-scheme morphism. -/
noncomputable def positiveLongRootSubgroup (i : Fin m) :
    AdditiveGroup.groupScheme R ⟶ groupScheme R m :=
  rootSubgroup (.positiveLong i)

/-- The positive long-root subgroup is the relative spectrum of its coordinate morphism,
transported to the named source and target schemes. -/
theorem positiveLongRootSubgroup_def (i : Fin m) :
    positiveLongRootSubgroup (R := R) i =
      eqToHom (AdditiveGroup.groupScheme_def R) ≫
        (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map
          (positiveLongRootSubgroupCoordinateMap i).op ≫
        eqToHom (groupScheme_def R m).symm := by
  rw [positiveLongRootSubgroup, positiveLongRootSubgroupCoordinateMap, rootSubgroup_def]

/-- **The negative long-root subgroup of `Sp₂ₘ` attached to `-2eᵢ`**, as an affine
group-scheme morphism. -/
noncomputable def negativeLongRootSubgroup (i : Fin m) :
    AdditiveGroup.groupScheme R ⟶ groupScheme R m :=
  rootSubgroup (.negativeLong i)

/-- The negative long-root subgroup is the relative spectrum of its coordinate morphism,
transported to the named source and target schemes. -/
theorem negativeLongRootSubgroup_def (i : Fin m) :
    negativeLongRootSubgroup (R := R) i =
      eqToHom (AdditiveGroup.groupScheme_def R) ≫
        (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map
          (negativeLongRootSubgroupCoordinateMap i).op ≫
        eqToHom (groupScheme_def R m).symm := by
  rw [negativeLongRootSubgroup, negativeLongRootSubgroupCoordinateMap, rootSubgroup_def]

/-- The affine group-scheme morphism `𝔾ₐ → Sp₂ₘ` attached to a short root. -/
noncomputable def shortRootSubgroup (family : GLSymplecticFin.ShortRootFamily) (hij : i ≠ j) :
    AdditiveGroup.groupScheme R ⟶ groupScheme R m :=
  rootSubgroup (.short family i j hij)

/-- The short-root subgroup is relative spectrum applied to its coordinate morphism. -/
theorem shortRootSubgroup_def (family : GLSymplecticFin.ShortRootFamily) (hij : i ≠ j) :
    shortRootSubgroup (R := R) family hij =
      eqToHom (AdditiveGroup.groupScheme_def R) ≫
        (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map
          (shortRootSubgroupCoordinateMap family hij).op ≫
        eqToHom (groupScheme_def R m).symm := by
  rw [shortRootSubgroup, shortRootSubgroupCoordinateMap, rootSubgroup_def]

/-- A symplectic root subgroup followed by the symplectic inclusion is a general-linear root
subgroup as soon as their coordinate morphisms match through the symplectic quotient. -/
private theorem rootSubgroup_comp_inclusion_of_coordinateMap
    (root : GLSymplecticFin.RootSubgroupIndex m) {a b : Fin (m + m)} (hab : a ≠ b)
    (h : coordinateMap R m ≫ rootSubgroupCoordinateMap root =
      GeneralLinear.rootSubgroupCoordinateMap hab) :
    rootSubgroup (R := R) root ≫ inclusion R m = GeneralLinear.rootSubgroup (R := R) hab := by
  rw [rootSubgroup_def, inclusion_def, GeneralLinear.hopfIdealInclusion_def,
    GeneralLinear.rootSubgroup_def]
  simp only [Category.assoc, eqToHom_refl, Category.id_comp]
  rw [CommHopfAlgCat.quotientSpecι_def]
  rw [← coordinateMap_def, ← Functor.map_comp_assoc, ← op_comp, h]

/-- The positive long-root subgroup followed by the symplectic inclusion is the corresponding
general-linear root subgroup. -/
@[simp]
theorem positiveLongRootSubgroup_comp_inclusion (i : Fin m) :
    positiveLongRootSubgroup (R := R) i ≫ inclusion R m =
      GeneralLinear.rootSubgroup (R := R)
        (Fin.finSumFinEquiv_inl_ne_inr i i) :=
  rootSubgroup_comp_inclusion_of_coordinateMap (.positiveLong i) _
    (coordinateMap_comp_positiveLongRootSubgroupCoordinateMap i)

/-- The negative long-root subgroup followed by the symplectic inclusion is the corresponding
general-linear root subgroup. -/
@[simp]
theorem negativeLongRootSubgroup_comp_inclusion (i : Fin m) :
    negativeLongRootSubgroup (R := R) i ≫ inclusion R m =
      GeneralLinear.rootSubgroup (R := R)
        (Fin.finSumFinEquiv_inr_ne_inl i i) :=
  rootSubgroup_comp_inclusion_of_coordinateMap (.negativeLong i) _
    (coordinateMap_comp_negativeLongRootSubgroupCoordinateMap i)

end Scheme

end TauCeti.Symplectic
