/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.GroupTheory.Divisible
public import Mathlib.GroupTheory.Torsion

import TauCeti.Algebra.Module.LocalizedModule.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Rational module structures on divisible torsion-free groups

A divisible torsion-free abelian group admits a rational module structure, unique by
`subsingleton_rat_module`. In particular, this applies to the quotient of a divisible abelian
group by its torsion subgroup. The existence statements leave the choice of structure local
to callers.

## Main results

* `TauCeti.nonempty_ratModule`: a divisible torsion-free abelian group admits a rational
  module structure.
* `TauCeti.nonempty_ratModule_quotient_torsion`: this applies to the quotient of a divisible
  abelian group by its torsion subgroup.
-/

public section

namespace TauCeti

open scoped nonZeroDivisors

/-- A divisible abelian group with injective multiplication by positive integers has a
rational vector-space structure. It is unique by `subsingleton_rat_module`. -/
theorem nonempty_ratModule (A : Type*) [AddCommGroup A] [DivisibleBy A ℕ] [HasUniqueDiv A] :
    Nonempty (Module ℚ A) := by
  let : DivisibleBy A ℤ := AddGroup.divisibleByIntOfDivisibleByNat A
  let : IsLocalizedModule ℤ⁰ (LinearMap.id : A →ₗ[ℤ] A) :=
    isLocalizedModule_id_of_bijective_smul fun n hn ↦
      ⟨zsmul_right_injective (nonZeroDivisors.ne_zero hn),
        DivisibleBy.surjective_smul A ℤ (nonZeroDivisors.ne_zero hn)⟩
  exact ⟨IsLocalizedModule.module (A := ℚ) ℤ⁰ (LinearMap.id : A →ₗ[ℤ] A)⟩

/-- The torsion-free quotient of a divisible abelian group admits a rational module structure.
This existence theorem leaves callers free to choose the structure and its basis. -/
theorem nonempty_ratModule_quotient_torsion (A : Type*) [AddCommGroup A] [DivisibleBy A ℕ] :
    Nonempty (Module ℚ (A ⧸ AddCommGroup.torsion A)) :=
  nonempty_ratModule _

end TauCeti
