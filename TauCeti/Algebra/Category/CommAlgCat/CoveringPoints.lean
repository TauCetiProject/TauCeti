/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic

/-!
# Covering points of a functor to algebras

A functor `ι` from a category of tests to `R`-algebras *has covering points* if every algebra
with a point in some test has one point in a test through which all its points in tests factor
(`CategoryTheory.Functor.HasCoveringPoints`). This is the hypothesis on `ι` under which Čech
descent along a single point computes cohomology of point functors on tests.

* `CategoryTheory.Functor.HasCoveringPoints`: covering points of a functor of tests.
* `CategoryTheory.Functor.hasCoveringPoints_iff`: its unfolding.

## Provenance

Adapted from the covering-point hypothesis of `New.Variety.IsAffinelyCovered.devissage_bijective`
in `src/Lib/PadicComparison/Descent/TestCovers.lean` of
`leanprover-community/riemann-hypothesis` at `bc0e48a9c6` (Apache 2.0, descended from
`lsernau/grh-lean`).
-/

public section

universe u v w

namespace CategoryTheory.Functor

variable {C : Type v} [Category.{w} C] {R : Type u} [CommRing R]

/-- A functor of tests has covering points if every algebra with a point in some test has one
point in a test through which all its points in tests factor. -/
def HasCoveringPoints (ι : C ⥤ CommAlgCat.{u} R) : Prop :=
  ∀ (A : CommAlgCat.{u} R), (∃ c : C, Nonempty (A ⟶ ι.obj c)) →
    ∃ (c : C) (x : A ⟶ ι.obj c), ∀ d : C,
      Function.Surjective (fun f : c ⟶ d ↦ x ≫ ι.map f)

/-- Unfolding of `HasCoveringPoints`: every algebra with a point in some test has one point in a
test through which all its points in tests factor. -/
theorem hasCoveringPoints_iff (ι : C ⥤ CommAlgCat.{u} R) :
    ι.HasCoveringPoints ↔
      ∀ (A : CommAlgCat.{u} R), (∃ c : C, Nonempty (A ⟶ ι.obj c)) →
        ∃ (c : C) (x : A ⟶ ι.obj c), ∀ d : C,
          Function.Surjective (fun f : c ⟶ d ↦ x ≫ ι.map f) :=
  Iff.rfl

end CategoryTheory.Functor
