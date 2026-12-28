/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Inserter.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Invertible structure arrows in an inserter

For functors `L R : C ⥤ D`, the invertible part of their inserter consists of an object
of `C` and an isomorphism between its two images. Using the same object on both sides
gives a diagonal object of the categorical pullback of `L` and `R`.
-/

public noncomputable section

open scoped CategoryTheory.Limits.CategoricalPullback

namespace CategoryTheory.Inserter

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]

/-- The full subcategory of the inserter on invertible structure arrows. -/
abbrev IsoInserter (L R : C ⥤ D) :=
  ObjectProperty.FullSubcategory (fun E : Inserter L R ↦ IsIso E.hom)

namespace IsoInserter

variable {L R : C ⥤ D} {E E' : IsoInserter L R}

/-- The projection which forgets the invertible structure arrow. -/
abbrev forget (L R : C ⥤ D) : IsoInserter L R ⥤ C :=
  ObjectProperty.ι (fun E : Inserter L R ↦ IsIso E.hom) ⋙ Inserter.proj L R

-- The body is exposed because the lemmas that `simps` generates hold by unfolding it.
/-- The object given by an object `X` of `C` and an isomorphism between its two images. -/
@[expose, simps obj_obj obj_hom]
def mk (X : C) (e : L.obj X ≅ R.obj X) : IsoInserter L R :=
  ⟨{ obj := X, hom := e.hom }, inferInstanceAs (IsIso e.hom)⟩

/-- The diagonal object with both components equal to the underlying object. -/
-- Expose both projections so they reduce to the same object in dependent formulas.
@[simps! fst snd iso_hom] abbrev diagonal (E : IsoInserter L R) : L ⊡ R :=
  haveI : IsIso E.obj.hom := E.property
  ⟨E.obj.obj, E.obj.obj, asIso E.obj.hom⟩

/-- The map between diagonal objects induced by an inserter morphism. -/
def diagonalMap (f : E ⟶ E') : diagonal E ⟶ diagonal E' :=
  ⟨f.hom.hom, f.hom.hom, f.hom.comm⟩

@[simp] theorem diagonalMap_fst (f : E ⟶ E') : (diagonalMap f).fst = f.hom.hom := (rfl)

@[simp] theorem diagonalMap_snd (f : E ⟶ E') : (diagonalMap f).snd = f.hom.hom := (rfl)

end IsoInserter

end CategoryTheory.Inserter
