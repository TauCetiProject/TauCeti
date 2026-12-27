/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExtensionByZero
public import TauCeti.Algebra.Homology.DerivedCategory.Adjunction
public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.CategoryTheory.Adjunction.Additive

/-!
# Derived extension by zero on a slice site

For a site with binary products, `SheafOfModules.derivedExtensionByZeroAdjunction` gives the
derived adjunction between extension by zero from `Over U` and restriction to `Over U`.
The hom-types into `U` must be small in the module universe, as they are on a preorder.
We assume abelian sheafification on both sites. `SheafOfModules.tExact_derivedExtensionByZero`
gives `t`-exactness without the binary products assumption on the site.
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
  [HasDerivedCategory.{b} (SheafOfModules.{a} (R.over U))]
  [HasDerivedCategory.{c} (SheafOfModules.{a} R)]

/-- Extension by zero preserves binary products by `preservesFiniteLimits_pullback_over`
and zero morphisms because it is a left adjoint. -/
instance additive_pullback_over :
    (pullback.{a} (F := Over.forget U) (𝟙 (R.over U))).Additive :=
  Functor.additive_of_preserves_binary_products _

variable [HasBinaryProducts C] in
/-- On derived categories, extension by zero from the slice is left adjoint to restriction.
The left adjoint is `t`-exact by `Functor.tExact_mapDerivedCategory`. -/
noncomputable def derivedExtensionByZeroAdjunction :
    (pullback.{a} (F := Over.forget U) (𝟙 (R.over U))).mapDerivedCategory ⊣
      (pushforward.{a} (F := Over.forget U) (𝟙 (R.over U))).mapDerivedCategory :=
  (pullbackPushforwardAdjunction (F := Over.forget U) (𝟙 (R.over U))).mapDerivedCategory

/-- The left adjoint in `derivedExtensionByZeroAdjunction` is exact for the canonical
`t`-structures. -/
theorem tExact_derivedExtensionByZero :
    (pullback.{a} (F := Over.forget U) (𝟙 (R.over U))).mapDerivedCategory.TExact
      TStructure.t TStructure.t :=
  inferInstance

end SheafOfModules
