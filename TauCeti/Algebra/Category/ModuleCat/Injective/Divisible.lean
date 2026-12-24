/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Injective

/-!
# Divisible groups are injective objects of `ModuleCat ℤ`

A divisible abelian group is an injective `ℤ`-module (Baer's criterion,
`Module.Baer.of_isDivisibleBy`), so it is an injective object of `ModuleCat ℤ`. This is the
`ModuleCat ℤ` counterpart of Mathlib's `AddCommGrpCat.injective_of_isDivisibleBy`. In particular
`ℚ`, `ℚ/ℤ = AddCircle (1 : ℚ)`, `ℝ` and `ℝ/ℤ` are injective objects of `ModuleCat ℤ`.
-/

public section

universe u

namespace ModuleCat

open CategoryTheory

/-- **A divisible abelian group is an injective object** of the category of `ℤ`-modules. -/
instance injective_of_isDivisibleBy (A : Type u) [AddCommGroup A] [IsDivisibleBy A ℕ] :
    Injective (of ℤ A) :=
  (AddCommGrpCat.injective_as_module_iff A).2 inferInstance

end ModuleCat
