/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.Preadditive.Transfer
public import TauCeti.CategoryTheory.Preadditive.ModCat.Basic
public import TauCeti.CategoryTheory.Preadditive.Opposite

/-!
# Restricting modules along an additive equivalence

An additive equivalence `e : S ≌ C` of preadditive categories induces an equivalence
`CategoryTheory.Equivalence.restrictModCat` from left `C`-modules to left `S`-modules
by precomposition with `e.op.functor`. Apply the same construction to `e.op` to restrict
right modules.
-/

public section

open CategoryTheory

universe w v u s

namespace CategoryTheory.Equivalence

variable {C : Type u} [Category.{v} C] [Preadditive C] {S : Type*} [Category* S] [Preadditive S]
  (e : S ≌ C) [e.functor.Additive]

/-- Restriction of left `C`-modules to left `S`-modules along an additive equivalence
`e : S ≌ C`. -/
@[expose] noncomputable def restrictModCat : TauCeti.ModCat.{w} C ≌ TauCeti.ModCat.{w} S :=
  e.op.additiveCongrLeft.symm

/-- Restriction of a left module precomposes its underlying functor with `e.op.functor`. -/
@[simp]
lemma restrictModCat_functor_obj_obj (F : TauCeti.ModCat.{w} C) :
    (e.restrictModCat.functor.obj F).obj = e.op.functor ⋙ F.obj :=
  (rfl)

/-- Restriction of a left module morphism whiskers its underlying natural transformation. -/
@[simp]
lemma restrictModCat_functor_map_hom {F F' : TauCeti.ModCat.{w} C} (f : F ⟶ F') :
    (e.restrictModCat.functor.map f).hom = Functor.whiskerLeft e.op.functor f.hom :=
  (rfl)

/-- The inverse of restriction precomposes the underlying module functor with `e.op.inverse`. -/
@[simp]
lemma restrictModCat_inverse_obj_obj (F : TauCeti.ModCat.{w} S) :
    (e.restrictModCat.inverse.obj F).obj = e.op.inverse ⋙ F.obj :=
  (rfl)

/-- The inverse of restriction whiskers the underlying natural transformation by `e.op.inverse`. -/
@[simp]
lemma restrictModCat_inverse_map_hom {F F' : TauCeti.ModCat.{w} S} (f : F ⟶ F') :
    (e.restrictModCat.inverse.map f).hom = Functor.whiskerLeft e.op.inverse f.hom :=
  (rfl)

end CategoryTheory.Equivalence

namespace TauCeti.ModCat

section SmallModel

variable (C : Type u) [Category.{v} C] [Preadditive C] [EssentiallySmall.{s} C]

namespace SmallModel

/-- The small model inherits its preadditive structure along the equivalence to `C`. -/
noncomputable scoped instance : Preadditive (CategoryTheory.SmallModel.{s} C) :=
  Preadditive.ofFullyFaithful (equivSmallModel.{s} C).fullyFaithfulInverse

/-- The equivalence from the small model to `C` is additive for the transported structure. -/
scoped instance : (equivSmallModel.{s} C).symm.functor.Additive :=
  (equivSmallModel.{s} C).symm.fullyFaithfulFunctor.additive_ofFullyFaithful

end SmallModel

open scoped SmallModel

/-- Restrict modules to an essentially small category's small model. The model universe
and the module-value universe may be chosen independently. -/
noncomputable abbrev restrictSmallModel :
    ModCat.{w} C ≌ ModCat.{w} (CategoryTheory.SmallModel.{s} C) :=
  (equivSmallModel.{s} C).symm.restrictModCat

end SmallModel

end TauCeti.ModCat
