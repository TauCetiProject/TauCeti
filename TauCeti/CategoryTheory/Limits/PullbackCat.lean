/-
Copyright (c) 2026 Tau Ceti Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti Contributors
-/
module

public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Bicategory.InducedBicategory
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Categories with pullbacks

`PullbackCat` bundles categories admitting pullbacks. Mathlib's `InducedBicategory`
applied to its projection to `Cat` gives the full sub-2-category with all functors and
natural transformations. This is the domain of the oplax span construction; functors
need not preserve pullbacks.
-/

public section

universe v u

namespace TauCeti

open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory

/-- A bundled category admitting pullbacks. -/
@[ext]
structure PullbackCat where
  /-- The underlying category. -/
  toCat : Cat.{v, u}
  /-- The underlying category admits pullbacks. -/
  [hasPullbacks : HasPullbacks toCat]

namespace PullbackCat

instance : CoeSort PullbackCat.{v, u} (Type u) := ⟨fun C ↦ C.toCat⟩

instance (C : PullbackCat.{v, u}) : Category.{v} C := C.toCat.str

attribute [instance] hasPullbacks

/-- An object of the full sub-bicategory of categories with pullbacks admits pullbacks. -/
-- Typeclass search does not unfold the induced bicategory's object synonym.
instance inducedHasPullbacks (C : InducedBicategory Cat.{v, u} PullbackCat.toCat) :
    HasPullbacks C := C.hasPullbacks

/-- Bundle a category with pullbacks as an object of `PullbackCat`. -/
@[implicit_reducible]
def of (C : Type u) [Category.{v} C] [HasPullbacks C] : PullbackCat.{v, u} :=
  { toCat := Cat.of C, hasPullbacks := ‹HasPullbacks C› }

@[simp]
theorem of_coe (C : PullbackCat.{v, u}) : of C = C := (rfl)

@[simp]
theorem toCat_of (C : Type u) [Category.{v} C] [HasPullbacks C] :
    (of C).toCat = Cat.of C := (rfl)

end PullbackCat

end TauCeti
