/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Zero finitely generated modules

A finitely generated module is a zero object of the category of finitely generated modules
exactly when its carrier is subsingleton. The zero object of `FGModuleCat` itself comes from the
`ContainsZero` instance for `ModuleCat.isFG` in `TauCeti.Algebra.Category.FGModuleCat.Basic`.
Over a nontrivial ring the zero object has finrank zero (`finrank_zero`). Over a trivial ring
every module has finrank one.
-/

public section

namespace FGModuleCat

open CategoryTheory CategoryTheory.Limits ZeroObject

universe v u

/-- A finitely generated module is a zero object exactly when its carrier is subsingleton. -/
theorem isZero_iff_subsingleton {R : Type u} [Ring R]
    {M : FGModuleCat.{v} R} : IsZero M ↔ Subsingleton M := by
  rw [← ModuleCat.isZero_iff_subsingleton]
  exact ⟨(ObjectProperty.ι _).map_isZero, .of_full_of_faithful_of_isZero (ObjectProperty.ι _) _⟩

/-- The zero object over a nontrivial ring has dimension zero. -/
@[simp]
theorem finrank_zero (R : Type u) [Ring R] [Nontrivial R] [HasZeroObject (FGModuleCat.{v} R)] :
    Module.finrank R (0 : FGModuleCat.{v} R) = 0 := by
  have : Subsingleton (0 : FGModuleCat.{v} R) := isZero_iff_subsingleton.mp (isZero_zero _)
  exact Module.finrank_zero_of_subsingleton

end FGModuleCat
