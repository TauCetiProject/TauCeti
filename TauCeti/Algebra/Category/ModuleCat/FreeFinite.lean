/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Finiteness.Defs

/-!
# Finitely generated free `ℤ`-modules

`TauCeti.isFreeFiniteIntModule` is the object property of `ModuleCat ℤ` of being a finitely
generated free `ℤ`-module, with its membership lemma `TauCeti.isFreeFiniteIntModule_iff`. The
objects of its full subcategory carry `Module.Free ℤ` and `Module.Finite ℤ` instances.

## Main definitions

* `TauCeti.isFreeFiniteIntModule`: the finitely generated free `ℤ`-modules.

## Main results

* `TauCeti.isFreeFiniteIntModule_iff`: membership in the subcategory.
-/

public section

open CategoryTheory

universe u

namespace TauCeti

/-- The finitely generated free `ℤ`-modules. -/
def isFreeFiniteIntModule : ObjectProperty (ModuleCat.{u} ℤ) :=
  fun M ↦ Module.Free ℤ M ∧ Module.Finite ℤ M

theorem isFreeFiniteIntModule_iff {M : ModuleCat.{u} ℤ} :
    isFreeFiniteIntModule M ↔ Module.Free ℤ M ∧ Module.Finite ℤ M :=
  Iff.rfl

instance (M : isFreeFiniteIntModule.{u}.FullSubcategory) : Module.Free ℤ M.obj :=
  (isFreeFiniteIntModule_iff.1 M.property).1

instance (M : isFreeFiniteIntModule.{u}.FullSubcategory) : Module.Finite ℤ M.obj :=
  (isFreeFiniteIntModule_iff.1 M.property).2

end TauCeti
