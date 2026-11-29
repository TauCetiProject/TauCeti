/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Zero objects in `ModuleCat`

Any zero object in `ModuleCat R` has a subsingleton carrier (`ModuleCat.subsingleton_of_isZero`),
and is therefore a finite `R`-module (`ModuleCat.moduleFinite_of_isZero`).
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace ModuleCat

universe v u

/-- A zero object in `ModuleCat R` is a finite `R`-module. -/
theorem moduleFinite_of_isZero {R : Type u} [Ring R] {M : ModuleCat.{v} R} (hM : IsZero M) :
    Module.Finite R M :=
  have := subsingleton_of_isZero hM
  inferInstance

end ModuleCat
