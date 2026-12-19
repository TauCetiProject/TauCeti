/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.CategoryTheory.Yoneda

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

## References

* `grh-lean`, https://github.com/lsernau/grh-lean (revision `72fead1`), file
  `src/Lib/Cohomology/Etale/Basic.lean` (declaration `New.Variety.pointsToBase`); Apache 2.0,
  Copyright 2026 Anthropic, PBC.
-/

public section

open CategoryTheory Opposite

universe u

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
@[expose] noncomputable def ringPointsToBase : X.ringPoints ⟶ uliftCoyoneda.{0}.obj (op R) where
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
  rfl

/-- The spectrum of the structure map of a point `x` is `x ≫ s`. -/
lemma specMap_ringPointsToBase_app_down {A : CommRingCat.{u}} (x : Spec A ⟶ X) :
    Spec.map (s.ringPointsToBase.app A x).down = x ≫ s :=
  Spec.map_preimage _

end Hom

end AlgebraicGeometry.Scheme
