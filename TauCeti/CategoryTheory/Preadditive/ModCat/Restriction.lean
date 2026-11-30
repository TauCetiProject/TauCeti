/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Basic

/-!
# Restricting modules along an additive equivalence

An additive equivalence `e : S ≌ C` of preadditive categories induces equivalences
`CategoryTheory.Equivalence.restrictModCatLeft` and
`CategoryTheory.Equivalence.restrictModCatRight` from left and right `C`-modules to left and right
`S`-modules, given by precomposition with `e`.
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

/-- Restriction of right `C`-modules to right `S`-modules along an additive equivalence
`e : S ≌ C`. -/
@[expose] noncomputable def restrictModCatRight : TauCeti.ModCat.{w} Cᵒᵖ ≌ TauCeti.ModCat.{w} Sᵒᵖ :=
  have : e.op.op.functor.Additive := Functor.op_additive e.functor.op
  e.op.op.additiveCongrLeft.symm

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

/-- Restriction of a right module precomposes its underlying functor with `e.op.op.functor`. -/
@[simp]
lemma restrictModCatRight_functor_obj_obj (G : TauCeti.ModCat.{w} Cᵒᵖ) :
    (e.restrictModCatRight.functor.obj G).obj = e.op.op.functor ⋙ G.obj :=
  (rfl)

/-- Restriction of a right module morphism whiskers its underlying natural transformation. -/
@[simp]
lemma restrictModCatRight_functor_map_hom {G G' : TauCeti.ModCat.{w} Cᵒᵖ} (g : G ⟶ G') :
    (e.restrictModCatRight.functor.map g).hom = Functor.whiskerLeft e.op.op.functor g.hom :=
  (rfl)

end CategoryTheory.Equivalence
