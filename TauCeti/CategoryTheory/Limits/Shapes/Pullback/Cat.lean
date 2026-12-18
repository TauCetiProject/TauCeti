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
The initial construction is adapted from
[Tau Ceti PR #62125](https://github.com/TauCetiProject/TauCeti/pull/62125); the functor and natural-transformation API makes the induced structure usable
without accessing its implementation wrappers.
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

variable {C D E : CatWithPullbacks.{u, v}}

/-- The functor underlying a morphism of categories with pullbacks. -/
-- Exposed so the endpoints of natural transformations reduce to ordinary functors.
@[expose, implicit_reducible]
def toFunctor (F : C ⟶ D) : C ⥤ D := F.hom.toFunctor

/-- Regard any functor as a morphism of categories with pullbacks. -/
-- Exposed so a transformation between ordinary functors can be used by mkHom₂ below.
@[expose, implicit_reducible]
def mkHom (F : C ⥤ D) : C ⟶ D := InducedBicategory.mkHom F.toCatHom

@[simp]
theorem toFunctor_mkHom (F : C ⥤ D) : toFunctor (mkHom F) = F := (rfl)

@[simp]
theorem mkHom_toFunctor (F : C ⟶ D) : mkHom (toFunctor F) = F := (rfl)

@[ext]
theorem hom_ext {F G : C ⟶ D} (h : toFunctor F = toFunctor G) : F = G :=
  InducedBicategory.hom_ext (Cat.Hom.ext h)

@[simp]
theorem toFunctor_id (C : CatWithPullbacks.{u, v}) : toFunctor (𝟙 C) = 𝟭 C := (rfl)

@[simp]
theorem toFunctor_comp (F : C ⟶ D) (G : D ⟶ E) :
    toFunctor (F ≫ G) = toFunctor F ⋙ toFunctor G := (rfl)

/-- The natural transformation underlying a 2-cell. -/
def toNatTrans {F G : C ⟶ D} (α : F ⟶ G) : toFunctor F ⟶ toFunctor G :=
  α.hom.toNatTrans

/-- Regard a natural transformation as a 2-cell between categories with pullbacks. -/
def mkHom₂ {F G : C ⟶ D} (α : toFunctor F ⟶ toFunctor G) : F ⟶ G :=
  ⟨α.toCatHom₂⟩

@[simp]
theorem toNatTrans_mkHom₂ {F G : C ⟶ D} (α : toFunctor F ⟶ toFunctor G) :
    toNatTrans (mkHom₂ α) = α := (rfl)

@[simp]
theorem mkHom₂_toNatTrans {F G : C ⟶ D} (α : F ⟶ G) :
    mkHom₂ (toNatTrans α) = α := (rfl)

@[ext]
theorem hom₂_ext {F G : C ⟶ D} {α β : F ⟶ G}
    (h : toNatTrans α = toNatTrans β) : α = β :=
  InducedBicategory.hom₂_ext (Cat.Hom₂.ext h)

@[simp]
theorem toNatTrans_id (F : C ⟶ D) : toNatTrans (𝟙 F) = 𝟙 (toFunctor F) := (rfl)

@[simp]
theorem toNatTrans_comp {F G H : C ⟶ D} (α : F ⟶ G) (β : G ⟶ H) :
    toNatTrans (α ≫ β) = toNatTrans α ≫ toNatTrans β := (rfl)

@[simp]
theorem toNatTrans_whiskerLeft (F : C ⟶ D) {G H : D ⟶ E} (α : G ⟶ H) :
    toNatTrans (F ◁ α) = Functor.whiskerLeft (toFunctor F) (toNatTrans α) := (rfl)

@[simp]
theorem toNatTrans_whiskerRight {F G : C ⟶ D} (α : F ⟶ G) (H : D ⟶ E) :
    toNatTrans (α ▷ H) = Functor.whiskerRight (toNatTrans α) (toFunctor H) := (rfl)

end CatWithPullbacks

end TauCeti
