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

## Main declarations

* `CategoryTheory.Inserter.IsoInserter`: the category of objects `X` of `C` with an isomorphism
  `L X ≅ R X`, with its objects `IsoInserter.mk` and its isomorphisms `IsoInserter.isoMk`;
* `CategoryTheory.Inserter.IsoInserter.forget`: the projection to `C`;
* `CategoryTheory.Inserter.IsoInserter.structureIso`: the universal natural isomorphism between the
  composites of `forget` with `L` and with `R`.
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

/-- An object is given by its underlying object and its structure arrow. -/
@[simp]
theorem mk_diagonal_iso (E : IsoInserter L R) : mk E.obj.obj (diagonal E).iso = E := (rfl)

/-- Two morphisms of the iso-inserter are equal if their underlying morphisms are. -/
@[ext]
theorem hom_ext {f g : E ⟶ E'} (h : f.hom.hom = g.hom.hom) : f = g :=
  ObjectProperty.hom_ext _ (Inserter.hom_ext h)

-- The body is exposed because the lemmas that `simps` generates hold by unfolding it.
/-- An isomorphism of underlying objects compatible with the structure arrows is an isomorphism in
the iso-inserter. -/
@[expose, simps! hom_hom_hom inv_hom_hom]
def isoMk (e : E.obj.obj ≅ E'.obj.obj)
    (h : L.map e.hom ≫ E'.obj.hom = E.obj.hom ≫ R.map e.hom) : E ≅ E' :=
  ObjectProperty.isoMk _ (Inserter.mkIso e h)

variable (L R) in
-- The body is exposed because the lemmas that `simps` generates hold by unfolding it.
/-- The structure arrows of the objects of the iso-inserter, as a natural isomorphism. -/
@[expose, simps! hom_app inv_app]
def structureIso : forget L R ⋙ L ≅ forget L R ⋙ R :=
  NatIso.ofComponents (fun E ↦ (diagonal E).iso) fun f ↦ f.hom.comm

/-- The map between diagonal objects induced by an inserter morphism. -/
def diagonalMap (f : E ⟶ E') : diagonal E ⟶ diagonal E' :=
  ⟨f.hom.hom, f.hom.hom, f.hom.comm⟩

@[simp] theorem diagonalMap_fst (f : E ⟶ E') : (diagonalMap f).fst = f.hom.hom := (rfl)

@[simp] theorem diagonalMap_snd (f : E ⟶ E') : (diagonalMap f).snd = f.hom.hom := (rfl)

end IsoInserter

end CategoryTheory.Inserter
