/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Basic

/-!
# Restricting modules along an additive equivalence

An additive equivalence `e : S ≌ C` of preadditive categories induces an equivalence
`CategoryTheory.Equivalence.restrictModCatLeft` from left `C`-modules to left `S`-modules
by precomposition with `e.op.functor`. Apply the same construction to `e.op` to restrict
right modules.
-/

public section

open CategoryTheory

universe w v u

namespace CategoryTheory.Equivalence

variable {C : Type u} [Category.{v} C] [Preadditive C] {S : Type*} [Category* S] [Preadditive S]
  (e : S ≌ C) [e.functor.Additive]

/-- Restriction of left `C`-modules to left `S`-modules along an additive equivalence
`e : S ≌ C`. -/
@[expose] noncomputable def restrictModCatLeft : TauCeti.ModCat.{w} C ≌ TauCeti.ModCat.{w} S :=
  have : e.op.functor.Additive := Functor.op_additive e.functor
  e.op.additiveCongrLeft.symm

/-- Restriction of a left module precomposes its underlying functor with `e.op.functor`. -/
@[simp]
lemma restrictModCatLeft_functor_obj_obj (F : TauCeti.ModCat.{w} C) :
    (e.restrictModCatLeft.functor.obj F).obj = e.op.functor ⋙ F.obj :=
  (rfl)

/-- Restriction of a left module morphism whiskers its underlying natural transformation. -/
@[simp]
lemma restrictModCatLeft_functor_map_hom {F F' : TauCeti.ModCat.{w} C} (f : F ⟶ F') :
    (e.restrictModCatLeft.functor.map f).hom = Functor.whiskerLeft e.op.functor f.hom :=
  (rfl)

/-- The inverse of restriction precomposes the underlying module functor with `e.op.inverse`. -/
@[simp]
lemma restrictModCatLeft_inverse_obj_obj (F : TauCeti.ModCat.{w} S) :
    (e.restrictModCatLeft.inverse.obj F).obj = e.op.inverse ⋙ F.obj :=
  (rfl)

/-- The inverse of restriction whiskers the underlying natural transformation by `e.op.inverse`. -/
@[simp]
lemma restrictModCatLeft_inverse_map_hom {F F' : TauCeti.ModCat.{w} S} (f : F ⟶ F') :
    (e.restrictModCatLeft.inverse.map f).hom = Functor.whiskerLeft e.op.inverse f.hom :=
  (rfl)

end CategoryTheory.Equivalence
