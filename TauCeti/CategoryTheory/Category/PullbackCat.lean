/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.InducedBicategory
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# The 2-category of categories with pullbacks

`PullbackCat` is the full sub-2-category of `Cat` on categories admitting pullbacks.
Its morphisms are arbitrary functors, and its 2-morphisms are natural transformations.
In particular, morphisms are not required to preserve pullbacks. This is the source
2-category for the normal oplax double functor construction on spans.

The bicategory structure and its strictness are inherited from `Cat` through Mathlib's
`Bicategory.InducedBicategory`.
-/

public section

universe u v

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

/-- The full sub-2-category of `Cat` on categories with pullbacks, with all functors
and natural transformations between them. -/
@[ext]
structure PullbackCat where
  /-- The underlying category. -/
  toCat : Cat.{v, u}
  /-- The underlying category admits pullbacks. -/
  [hasPullbacks : HasPullbacks toCat]

namespace PullbackCat

instance : CoeSort PullbackCat.{u, v} (Type u) := ⟨fun C ↦ C.toCat⟩

instance category (C : PullbackCat.{u, v}) : Category.{v} C := C.toCat.str

attribute [instance] hasPullbacks

/-- The bicategory structure is the full structure induced from `Cat`. -/
instance bicategory : Bicategory PullbackCat.{u, v} :=
  inferInstanceAs (Bicategory (Bicategory.InducedBicategory Cat PullbackCat.toCat))

/-- Composition of functors in `PullbackCat` is strictly associative and unital. -/
instance strict : Bicategory.Strict PullbackCat.{u, v} :=
  inferInstanceAs (Bicategory.Strict (Bicategory.InducedBicategory Cat PullbackCat.toCat))

/-- Regard a category with pullbacks as an object of `PullbackCat`. -/
@[implicit_reducible]
def of (C : Type u) [Category.{v} C] [HasPullbacks C] : PullbackCat.{u, v} :=
  { toCat := Cat.of C
    hasPullbacks := inferInstanceAs (HasPullbacks C) }

@[simp]
theorem toCat_of (C : Type u) [Category.{v} C] [HasPullbacks C] :
    (of C).toCat = Cat.of C := (rfl)

end PullbackCat

end TauCeti
