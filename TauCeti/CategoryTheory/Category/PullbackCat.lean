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

`TauCeti.PullbackCat` is the full sub-bicategory of `Cat` on categories with pullbacks.
Its arrows are arbitrary functors and its 2-cells are natural transformations. In particular,
functors are not required to preserve pullbacks. This is the domain of the oplax span
double-category construction.

All bicategory operations and strictness are inherited from Mathlib's `InducedBicategory`.
-/

public section

universe v u

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

/-- The full strict 2-category of categories with pullbacks, arbitrary functors and natural
transformations. -/
@[ext]
structure PullbackCat where
  /-- The underlying category. -/
  toCat : Cat.{v, u}
  /-- Pullbacks exist in the underlying category. -/
  [hasPullbacks : HasPullbacks toCat]

namespace PullbackCat

instance : CoeSort PullbackCat.{v, u} (Type u) := ⟨fun C ↦ C.toCat⟩

instance category (C : PullbackCat.{v, u}) : Category.{v} C := C.toCat.str

attribute [instance] hasPullbacks

/-- The bicategory structure is induced from `Cat` on the underlying categories. -/
instance bicategory : Bicategory PullbackCat.{v, u} :=
  inferInstanceAs (Bicategory (Bicategory.InducedBicategory Cat toCat))

/-- The inherited associator and unitors are equality isomorphisms. -/
instance strict : Bicategory.Strict PullbackCat.{v, u} :=
  inferInstanceAs (Bicategory.Strict (Bicategory.InducedBicategory Cat toCat))

/-- Bundle a category with pullbacks as an object of `PullbackCat`. -/
abbrev of (C : Type u) [Category.{v} C] [HasPullbacks C] : PullbackCat.{v, u} :=
  { toCat := Cat.of C, hasPullbacks := inferInstanceAs (HasPullbacks C) }

/-- The strict inclusion into the 2-category of categories. -/
abbrev forget : StrictPseudofunctor PullbackCat.{v, u} Cat.{v, u} :=
  Bicategory.InducedBicategory.forget

end PullbackCat

end TauCeti
