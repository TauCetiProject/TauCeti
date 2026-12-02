/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.CategoryTheory.ObjectProperty.CompleteLattice

/-!
# Finitely generated free modules

For a ring `R`, `TauCeti.isFreeModule R` is the object property of `ModuleCat R` of being a free
`R`-module, and `TauCeti.isFreeFiniteModule R` is its meet with Mathlib's `ModuleCat.isFG R`: the
finitely generated free `R`-modules. The objects of the full subcategory of
`TauCeti.isFreeFiniteModule R` carry `Module.Free R` and `Module.Finite R` instances. For `R = ℤ`
these are the lattices `ℤⁿ`.

## Main definitions

* `TauCeti.isFreeModule`: the free modules.
* `TauCeti.isFreeFiniteModule`: the finitely generated free modules.

## Main results

* `TauCeti.isFreeModule_iff`, `TauCeti.isFreeFiniteModule_iff`: membership.
-/

public section

open CategoryTheory

universe v u

namespace TauCeti

variable (R : Type u) [Ring R]

/-- Free modules, as a property of objects of `ModuleCat R`. -/
def isFreeModule : ObjectProperty (ModuleCat.{v} R) :=
  fun M ↦ Module.Free R M

/-- Finitely generated free modules, as a property of objects of `ModuleCat R`. -/
def isFreeFiniteModule : ObjectProperty (ModuleCat.{v} R) :=
  isFreeModule R ⊓ ModuleCat.isFG R

variable {R}

theorem isFreeModule_iff {M : ModuleCat.{v} R} : isFreeModule R M ↔ Module.Free R M :=
  Iff.rfl

theorem isFreeFiniteModule_iff {M : ModuleCat.{v} R} :
    isFreeFiniteModule R M ↔ Module.Free R M ∧ Module.Finite R M :=
  Iff.rfl

instance (M : (isFreeFiniteModule.{v} R).FullSubcategory) : Module.Free R M.obj :=
  (isFreeFiniteModule_iff.1 M.property).1

instance (M : (isFreeFiniteModule.{v} R).FullSubcategory) : Module.Finite R M.obj :=
  (isFreeFiniteModule_iff.1 M.property).2

end TauCeti
