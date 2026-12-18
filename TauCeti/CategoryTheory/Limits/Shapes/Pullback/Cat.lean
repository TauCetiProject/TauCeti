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

`TauCeti.CatWithPullbacks` is the full sub-2-category of `Cat` on categories admitting
pullbacks. Its arrows are arbitrary functors, and its 2-cells are natural transformations;
preservation of pullbacks is not required. This is the domain of constructions, such as
spans, whose objects require pullbacks but whose oplax functoriality does not.

The bicategory and its strictness are inherited from Mathlib's `InducedBicategory`.
-/

public section

universe u v

namespace TauCeti

open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory

/-- Categories admitting pullbacks, with all functors and natural transformations. -/
@[ext]
structure CatWithPullbacks where
  /-- The underlying category. -/
  toCat : Cat.{v, u}
  /-- Existence of pullbacks in the underlying category. -/
  [hasPullbacks : HasPullbacks toCat]

namespace CatWithPullbacks

instance : CoeSort CatWithPullbacks.{u, v} (Type u) := ⟨fun C ↦ C.toCat⟩

instance (C : CatWithPullbacks.{u, v}) : Category.{v} C := C.toCat.str

attribute [instance] hasPullbacks

/-- All functors and natural transformations form the hom-categories. -/
instance bicategory : Bicategory CatWithPullbacks.{u, v} :=
  inferInstanceAs (Bicategory (InducedBicategory Cat CatWithPullbacks.toCat))

/-- Composition of functors is strictly associative and unital. -/
instance strict : Bicategory.Strict CatWithPullbacks.{u, v} :=
  inferInstanceAs (Bicategory.Strict (InducedBicategory Cat CatWithPullbacks.toCat))

/-- Bundle a category admitting pullbacks as an object of `CatWithPullbacks`. -/
abbrev of (C : Type u) [Category.{v} C] [HasPullbacks C] : CatWithPullbacks.{u, v} :=
  { toCat := Cat.of C
    hasPullbacks := inferInstanceAs (HasPullbacks C) }

@[simp]
theorem toCat_of (C : Type u) [Category.{v} C] [HasPullbacks C] :
    (of C).toCat = Cat.of C := (rfl)

@[simp]
theorem of_coe (C : CatWithPullbacks.{u, v}) : of C = C := (rfl)

end CatWithPullbacks

end TauCeti
