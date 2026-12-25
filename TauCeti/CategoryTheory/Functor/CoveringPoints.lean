/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.Basic

/-!
# Covering points of a functor

A functor `ι : C ⥤ D` *has covering points* if every object `A` of `D` with a map to some
`ι.obj c` has one map `x : A ⟶ ι.obj c` through which every map `A ⟶ ι.obj d` factors as
`x ≫ ι.map f` (`CategoryTheory.Functor.HasCoveringPoints`). For a fully faithful `ι` from a category
of tests to `R`-algebras, this is the condition on `ι` used to prove flat base change for affinely
covered point functors by Čech descent.

* `CategoryTheory.Functor.HasCoveringPoints`: covering points of a functor.
* `CategoryTheory.Functor.hasCoveringPoints_iff`: its unfolding.

## Provenance

Adapted from the covering-point hypothesis of `New.Variety.IsAffinelyCovered.devissage_bijective`
in `src/Lib/PadicComparison/Descent/TestCovers.lean` of
`leanprover-community/riemann-hypothesis` at `bc0e48a9c6` (Apache 2.0, descended from
`lsernau/grh-lean`).
-/

public section

universe v w v' w'

namespace CategoryTheory.Functor

variable {C : Type v} [Category.{w} C] {D : Type v'} [Category.{w'} D]

/-- A functor `ι : C ⥤ D` has covering points if every object of `D` with a map to an object in
the image has one such map through which all of them factor. -/
def HasCoveringPoints (ι : C ⥤ D) : Prop :=
  ∀ A : D, (∃ c : C, Nonempty (A ⟶ ι.obj c)) →
    ∃ (c : C) (x : A ⟶ ι.obj c), ∀ d : C,
      Function.Surjective (fun f : c ⟶ d ↦ x ≫ ι.map f)

/-- Unfolding of `HasCoveringPoints`: every object of `D` with a map to an object in the image has
one such map through which all of them factor. -/
theorem hasCoveringPoints_iff (ι : C ⥤ D) :
    ι.HasCoveringPoints ↔
      ∀ A : D, (∃ c : C, Nonempty (A ⟶ ι.obj c)) →
        ∃ (c : C) (x : A ⟶ ι.obj c), ∀ d : C,
          Function.Surjective (fun f : c ⟶ d ↦ x ≫ ι.map f) :=
  Iff.rfl

end CategoryTheory.Functor
