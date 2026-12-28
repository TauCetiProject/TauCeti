/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pushforward.Exactness
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExtensionByZero
public import TauCeti.CategoryTheory.Adjunction.Additive
public import TauCeti.Algebra.Homology.DerivedCategory.Adjunction
public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.Basic

/-!
# Derived extension by zero on a slice site

For a site, `SheafOfModules.derivedExtensionByZeroAdjunction` gives the
derived adjunction between extension by zero from `Over U` and restriction to `Over U`.
The hom-types into `U` must be small in the module universe, as they are on a preorder.
We assume abelian sheafification on both sites and an isomorphism of coefficient sheaves.
-/

public section

open CategoryTheory Limits DerivedCategory

namespace SheafOfModules

universe u v w a b c

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J RingCat.{w}) (U : C) [∀ X : C, Small.{a} (X ⟶ U)]
  [HasSheafify J AddCommGrpCat.{a}] [J.WEqualsLocallyBijective AddCommGrpCat.{a}]
  [HasSheafify (J.over U) AddCommGrpCat.{a}]
  [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{a}]
  {S : Sheaf (J.over U) RingCat.{w}}
  (φ : S ⟶ ((Over.forget U).sheafPushforwardContinuous RingCat.{w} (J.over U) J).obj R)
  [IsIso φ]
  [HasDerivedCategory.{b} (SheafOfModules.{a} S)]
  [HasDerivedCategory.{c} (SheafOfModules.{a} R)]

/-- On derived categories, extension by zero from the slice is left adjoint to restriction. -/
noncomputable def derivedExtensionByZeroAdjunction :
    (pullback.{a} (F := Over.forget U) φ).mapDerivedCategory ⊣
      (pushforward.{a} (F := Over.forget U) φ).mapDerivedCategory :=
  (pullbackPushforwardAdjunction (F := Over.forget U) φ).mapDerivedCategory

lemma derivedExtensionByZeroAdjunction_def :
    derivedExtensionByZeroAdjunction R U φ =
      (pullbackPushforwardAdjunction (F := Over.forget U) φ).mapDerivedCategory := by
  rfl

end SheafOfModules
