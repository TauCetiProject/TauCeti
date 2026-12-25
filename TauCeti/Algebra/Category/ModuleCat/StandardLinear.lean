/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
import TauCeti.CategoryTheory.Linear.Int

/-!
# The standard linear structure of a category of modules

Let `R` be a commutative ring. Mathlib makes `ModuleCat R` an `R`-linear category, with `r • f` the
map `x ↦ r • f x`. For `R = ℤ` instance search finds instead the `ℤ`-linear structure
`CategoryTheory.Linear.preadditiveIntLinear` of a preadditive category, which is equal to it but not
by definition. The class `ModuleCat.IsStandardLinear` says that a given `R`-linear structure on
`ModuleCat R` is equal to Mathlib's. It holds for both structures, so a construction that must
compare the scalars of a module of morphisms with those of their target can be made for the two at
once, taking the linear structure as an instance argument.

## Main definitions

* `ModuleCat.IsStandardLinear`: an `R`-linear structure on `ModuleCat R` is Mathlib's. There are
  instances for Mathlib's structure and, when `R = ℤ`, for every `ℤ`-linear structure.
-/

public section

open CategoryTheory

universe v u

namespace ModuleCat

/-- An `R`-linear structure on `ModuleCat R` is **standard** if it is equal to Mathlib's, for which
`r • f` is the map `x ↦ r • f x`. -/
class IsStandardLinear (R : Type u) [CommRing R] [i : Linear R (ModuleCat.{v} R)] : Prop where
  /-- The linear structure is Mathlib's. -/
  eq_instLinear (R) : i = ModuleCat.instLinear

/-- Mathlib's linear structure is standard. -/
instance (R : Type u) [CommRing R] : IsStandardLinear.{v} R (i := ModuleCat.instLinear) :=
  ⟨rfl⟩

/-- Every `ℤ`-linear structure on the category of abelian groups is standard. -/
instance [Linear ℤ (ModuleCat.{v} ℤ)] : IsStandardLinear.{v} ℤ :=
  ⟨Subsingleton.elim _ _⟩

end ModuleCat
