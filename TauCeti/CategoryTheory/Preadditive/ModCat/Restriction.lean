/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Transfer
public import TauCeti.CategoryTheory.Preadditive.ModCat.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.UnderlyingPresheaf
public import TauCeti.CategoryTheory.Preadditive.Opposite
public import TauCeti.CategoryTheory.Preadditive.SmallModel

import TauCeti.CategoryTheory.Linear.LinearFunctor
import TauCeti.CategoryTheory.Preadditive.ModCat.Linear

/-!
# Restricting modules along an additive equivalence

An additive equivalence `e : S ≌ C` of preadditive categories induces an equivalence
`CategoryTheory.Equivalence.restrictModCat` from left `C`-modules to left `S`-modules
by precomposition with `e.op.functor`. Apply the same construction to `e.op` to restrict
right modules. When `e` is `R`-linear, so is restriction, for the `R`-linear structures on modules
induced by the sources.

`TauCeti.ModCat.restrictAsSmall` applies this equivalence to `AsSmall.down`.
For an essentially small source, `TauCeti.ModCat.restrictSmallModel` restricts modules to its
small model. Both constructions allow an independent module-value universe. Use
`open scoped SmallModel` for the transported preadditive structure on the small model.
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

/-- Action of a restricted left module on a morphism. -/
@[simp]
lemma restrictModCat_functor_obj_map_apply (F : TauCeti.ModCat.{w} C) {X Y : S} (g : X ⟶ Y)
    (x : F.obj.obj (Opposite.op (e.functor.obj Y))) :
    (e.restrictModCat.functor.obj F).obj.map g.op x = F.obj.map (e.functor.map g).op x :=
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

/-- Action of an inverse-restricted left module on a morphism. -/
@[simp]
lemma restrictModCat_inverse_obj_map_apply (F : TauCeti.ModCat.{w} S) {X Y : C} (g : X ⟶ Y)
    (x : F.obj.obj (Opposite.op (e.inverse.obj Y))) :
    (e.restrictModCat.inverse.obj F).obj.map g.op x = F.obj.map (e.inverse.map g).op x :=
  (rfl)

/-- The inverse of restriction whiskers the underlying natural transformation by `e.op.inverse`. -/
@[simp]
lemma restrictModCat_inverse_map_hom {F F' : TauCeti.ModCat.{w} S} (f : F ⟶ F') :
    (e.restrictModCat.inverse.map f).hom = Functor.whiskerLeft e.op.inverse f.hom :=
  (rfl)

/-- Restriction of modules is additive, as the inverse of the additive equivalence
`e.op.additiveCongrLeft`. -/
instance : (e.restrictModCat.{w}).functor.Additive :=
  inferInstanceAs (e.op.additiveCongrLeft (E := AddCommGrpCat.{w})).inverse.Additive

open scoped TauCeti.ModCat in
/-- Restriction of modules along an `R`-linear additive equivalence is `R`-linear for the
structures `TauCeti.ModCat.linear` induced by the sources. -/
instance restrictModCat_functor_linear (R : Type*) [Ring R] [Linear R C] [Linear R S]
    [e.functor.Linear R] : (e.restrictModCat.{w}).functor.Linear R :=
  haveI : e.op.functor.Linear R := inferInstanceAs (e.functor.op.Linear R)
  inferInstanceAs ((e.op.functor.additiveWhiskeringLeft AddCommGrpCat.{w}).Linear R)

/-- Restricting modules along `e : S ≌ C` commutes with taking underlying presheaves. -/
noncomputable def restrictModCatFunctorCompToPresheafIso :
    e.restrictModCat.functor ⋙ TauCeti.ModCat.toPresheaf.{w} S ≅
      TauCeti.ModCat.toPresheaf.{w} C ⋙
        (Functor.whiskeringLeft _ _ _).obj e.op.functor :=
  -- By `restrictModCat_functor_obj_obj`, `e.restrictModCat.functor` precomposes with
  -- `e.op.functor`, so composing with `ModCat.toPresheaf` is definitionally whiskering.
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by
    ext
    rfl)

@[simp]
lemma restrictModCatFunctorCompToPresheafIso_hom_app (F : TauCeti.ModCat.{w} C) :
    e.restrictModCatFunctorCompToPresheafIso.hom.app F = 𝟙 _ :=
  (rfl)

@[simp]
lemma restrictModCatFunctorCompToPresheafIso_inv_app (F : TauCeti.ModCat.{w} C) :
    e.restrictModCatFunctorCompToPresheafIso.inv.app F = 𝟙 _ :=
  (rfl)

/-- The inverse of `restrictModCat` commutes with taking underlying presheaves. -/
noncomputable def restrictModCatInverseCompToPresheafIso :
    e.restrictModCat.inverse ⋙ TauCeti.ModCat.toPresheaf.{w} C ≅
      TauCeti.ModCat.toPresheaf.{w} S ⋙
        (Functor.whiskeringLeft _ _ _).obj e.op.inverse :=
  -- By `restrictModCat_inverse_obj_obj`, `e.restrictModCat.inverse` precomposes with
  -- `e.op.inverse`, so composing with `ModCat.toPresheaf` is definitionally whiskering.
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by
    ext
    rfl)

@[simp]
lemma restrictModCatInverseCompToPresheafIso_hom_app (G : TauCeti.ModCat.{w} S) :
    e.restrictModCatInverseCompToPresheafIso.hom.app G = 𝟙 _ :=
  (rfl)

@[simp]
lemma restrictModCatInverseCompToPresheafIso_inv_app (G : TauCeti.ModCat.{w} S) :
    e.restrictModCatInverseCompToPresheafIso.inv.app G = 𝟙 _ :=
  (rfl)

end CategoryTheory.Equivalence

namespace TauCeti.ModCat

/-- Restrict modules along `AsSmall.down`, leaving their value universe unchanged. -/
noncomputable abbrev restrictAsSmall {C : Type u} [Category.{v} C] [Preadditive C] :
    ModCat.{w} C ≌ ModCat.{w} (AsSmall.{s} C) :=
  let e : AsSmall.{s} C ≌ C := AsSmall.equiv.symm
  have : e.functor.Additive := inferInstanceAs (AsSmall.down (C := C)).Additive
  e.restrictModCat

open scoped SmallModel

variable (C : Type u) [Category.{v} C] [Preadditive C] [EssentiallySmall.{s} C]

/-- Restrict modules to an essentially small category's small model. The model universe
and the module-value universe may be chosen independently. -/
noncomputable abbrev restrictSmallModel :
    ModCat.{w} C ≌ ModCat.{w} (CategoryTheory.SmallModel.{s} C) :=
  (equivSmallModel.{s} C).symm.restrictModCat

end TauCeti.ModCat
