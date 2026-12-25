/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.CategoryTheory.Yoneda
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.BaseChange.Basic

/-!
# The functor of points of a scheme on rings

For a scheme `X`, the functor of points on rings sends a ring `A` to the set of morphisms
`Spec A ⟶ X`. A morphism `s : X ⟶ Spec R` gives each point `x : Spec A ⟶ X` a structure map
`R ⟶ A`, the ring map whose spectrum is `x ≫ s`; these form a map to the functor `Hom(R, -)`
corepresented by `R`.

## Main definitions

* `AlgebraicGeometry.Scheme.ringPoints X`: the functor of points of `X` on rings.
* `AlgebraicGeometry.Scheme.Hom.ringPointsToBase s`: the structure maps `X(A) ⟶ Hom(R, A)` given
  by a morphism `s : X ⟶ Spec R`.
* `AlgebraicGeometry.Scheme.Hom.ringPointsMap f`: the map of points `x ↦ x ≫ f` induced by a
  morphism of schemes `f : X ⟶ Y`.
* `AlgebraicGeometry.Scheme.baseChangeRingPoints R`: the functor of points of the base change
  `X_T` of a scheme `X` over `Spec R` to an `R`-algebra `T`, covariant in `X` and contravariant in
  `T`, and `AlgebraicGeometry.Scheme.baseChangeRingPointsULift R`, the same with values lifted to
  a universe `max u w`.

## References

* `grh-lean`, https://github.com/lsernau/grh-lean (revision `72fead1`), files
  `src/Lib/Cohomology/Etale/Basic.lean` (declaration `New.Variety.pointsToBase`) and
  `src/Lib/Cohomology/Etale/EllAdicCohomology.lean` (declaration `New.Variety.geomPoints`, from
  which `AlgebraicGeometry.Scheme.baseChangeRingPoints` is adapted); Apache 2.0,
  Copyright 2026 Anthropic, PBC.
-/

public section

open CategoryTheory Opposite

universe w u

namespace AlgebraicGeometry.Scheme

/-- The functor of points of a scheme `X` on rings: a ring `A` goes to the morphisms
`Spec A ⟶ X`, and a ring map `f : A ⟶ B` acts by precomposition with `Spec.map f`. -/
@[expose] noncomputable def ringPoints (X : Scheme.{u}) : CommRingCat.{u} ⥤ Type u :=
  Scheme.Spec.rightOp ⋙ yoneda.obj X

@[simp]
lemma ringPoints_obj (X : Scheme.{u}) (A : CommRingCat.{u}) :
    X.ringPoints.obj A = (Spec A ⟶ X) :=
  (rfl)

@[simp]
lemma ringPoints_map_apply (X : Scheme.{u}) {A B : CommRingCat.{u}} (f : A ⟶ B)
    (x : X.ringPoints.obj A) : X.ringPoints.map f x = Spec.map f ≫ x :=
  rfl

namespace Hom

variable {X : Scheme.{u}} {R : CommRingCat.{u}} (s : X ⟶ Spec R)

/-- The structure maps of the points of `X` over `R`: a point `x : Spec A ⟶ X` goes to the ring
map `R ⟶ A` whose spectrum is `x ≫ s`. -/
noncomputable def ringPointsToBase : X.ringPoints ⟶ uliftCoyoneda.{0}.obj (op R) where
  app A := ↾fun x : Spec A ⟶ X ↦ ULift.up (Spec.preimage (x ≫ s))
  naturality A B f := by
    ext (x : Spec A ⟶ X)
    -- `Spec.preimage ((Spec.map f ≫ x) ≫ s) = Spec.preimage (x ≫ s) ≫ f`. `simp` does not close
    -- this, as the composite `Spec.map f ≫ x` is stated in `X.ringPoints.obj B`.
    exact congrArg ULift.up <| (congrArg Spec.preimage (Category.assoc (Spec.map f) x s)).trans <|
      (Spec.preimage_comp _ _).trans (congrArg (Spec.preimage (x ≫ s) ≫ ·) (Spec.preimage_map f))

/-- The structure map of a point `x` is the ring map whose spectrum is `x ≫ s`. -/
@[simp]
lemma ringPointsToBase_app_down {A : CommRingCat.{u}} (x : Spec A ⟶ X) :
    (s.ringPointsToBase.app A x).down = Spec.preimage (x ≫ s) :=
  (rfl)

/-- The spectrum of the structure map of a point `x` is `x ≫ s`. -/
lemma specMap_ringPointsToBase_app_down {A : CommRingCat.{u}} (x : Spec A ⟶ X) :
    Spec.map (s.ringPointsToBase.app A x).down = x ≫ s :=
  Spec.map_preimage _

end Hom

namespace Hom

/-- The map of points `X(A) ⟶ Y(A)`, `x ↦ x ≫ f`, induced by a morphism of schemes `f : X ⟶ Y`. -/
noncomputable def ringPointsMap {X Y : Scheme.{u}} (f : X ⟶ Y) : X.ringPoints ⟶ Y.ringPoints :=
  Scheme.Spec.rightOp.whiskerLeft (yoneda.map f)

@[simp]
lemma ringPointsMap_app_apply {X Y : Scheme.{u}} (f : X ⟶ Y) {A : CommRingCat.{u}}
    (x : Spec A ⟶ X) : f.ringPointsMap.app A x = x ≫ f :=
  (rfl)

/-- The identity induces the identity on points. -/
@[simp]
lemma ringPointsMap_id (X : Scheme.{u}) : (𝟙 X : X ⟶ X).ringPointsMap = 𝟙 X.ringPoints := by
  ext A (x : Spec A ⟶ X)
  exact Category.comp_id x

/-- A composite induces the composite of the maps of points. -/
@[simp]
lemma ringPointsMap_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).ringPointsMap = f.ringPointsMap ≫ g.ringPointsMap := by
  ext A (x : Spec A ⟶ X)
  exact (Category.assoc x f g).symm

/-- The structure maps of the points of `X` over `R`, through `f : X ⟶ Y` and `s : Y ⟶ Spec R`,
are those given by `f ≫ s`. -/
@[reassoc (attr := simp)]
lemma ringPointsMap_ringPointsToBase {X Y : Scheme.{u}} {R : CommRingCat.{u}} (f : X ⟶ Y)
    (s : Y ⟶ Spec R) : f.ringPointsMap ≫ s.ringPointsToBase = (f ≫ s).ringPointsToBase := by
  ext A (x : Spec A ⟶ X)
  refine ULift.ext ?_
  -- `rw [NatTrans.comp_app, types_comp_apply, ringPointsMap_app_apply]` fails here: after `ext` the
  -- point `x` has type `Spec A ⟶ X`, while the composite expects `X.ringPoints.obj A`, so the
  -- evaluation of the composite at `x` is stated by `change`.
  change (s.ringPointsToBase.app A (x ≫ f)).down = ((f ≫ s).ringPointsToBase.app A x).down
  rw [ringPointsToBase_app_down, ringPointsToBase_app_down, Category.assoc]

end Hom

/-! ### Base change of the functor of points -/

variable (R : CommRingCat.{u})

/-- The base changes of the functors of points of schemes over `Spec R`: a scheme `X` over
`Spec R` and an `R`-algebra `T` (an object of `Under R`) go to the functor of points of `X_T`,
whose `B`-points are the pairs of a point `x : Spec B ⟶ X` and a ring map `φ : T ⟶ B` inducing
the same map out of `R` (`CategoryTheory.Functor.baseChange`). A morphism `f : X ⟶ Y` over
`Spec R` acts by `(x, φ) ↦ (x ≫ f, φ)` (`CategoryTheory.Functor.mapBaseChange`). It is covariant
in `X` and contravariant in `T`. -/
@[expose] noncomputable def baseChangeRingPoints :
    Over (Spec R) ⥤ (Under R)ᵒᵖ ⥤ CommRingCat.{u} ⥤ Type u where
  obj X := Functor.baseChange.{0} X.left.ringPoints X.hom.ringPointsToBase
  map f := Functor.mapBaseChange f.left.ringPointsMap
    (by rw [Hom.ringPointsMap_ringPointsToBase, Over.w f])
  map_id X := by
    simp only [Over.id_left, Hom.ringPointsMap_id]
    exact Functor.mapBaseChange_id _ _
  map_comp f g := by
    simp only [Over.comp_left, Hom.ringPointsMap_comp]
    exact Functor.mapBaseChange_comp _ _ _ _

@[simp]
lemma baseChangeRingPoints_obj (X : Over (Spec R)) :
    (baseChangeRingPoints R).obj X =
      Functor.baseChange.{0} X.left.ringPoints X.hom.ringPointsToBase :=
  (rfl)

@[simp]
lemma baseChangeRingPoints_map {X Y : Over (Spec R)} (f : X ⟶ Y) :
    (baseChangeRingPoints R).map f = Functor.mapBaseChange f.left.ringPointsMap
      (by rw [Hom.ringPointsMap_ringPointsToBase, Over.w f]) :=
  (rfl)

/-- The functor `baseChangeRingPoints R` with values lifted to the universe `max u w`. -/
@[expose] noncomputable def baseChangeRingPointsULift :
    Over (Spec R) ⥤ (Under R)ᵒᵖ ⥤ CommRingCat.{u} ⥤ Type (max u w) :=
  baseChangeRingPoints R ⋙ (Functor.whiskeringRight _ _ _).obj
    ((Functor.whiskeringRight _ _ _).obj uliftFunctor.{w, u})

@[simp]
lemma baseChangeRingPointsULift_obj (X : Over (Spec R)) :
    (baseChangeRingPointsULift.{w} R).obj X =
      (baseChangeRingPoints R).obj X ⋙
        (Functor.whiskeringRight _ _ _).obj uliftFunctor.{w, u} :=
  (rfl)

@[simp]
lemma baseChangeRingPointsULift_map {X Y : Over (Spec R)} (f : X ⟶ Y) :
    (baseChangeRingPointsULift.{w} R).map f =
      Functor.whiskerRight ((baseChangeRingPoints R).map f)
        ((Functor.whiskeringRight _ _ _).obj uliftFunctor.{w, u}) :=
  (rfl)

end AlgebraicGeometry.Scheme
