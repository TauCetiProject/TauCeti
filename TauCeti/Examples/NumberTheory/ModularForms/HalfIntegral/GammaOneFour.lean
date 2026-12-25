/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.HalfIntegral.LevelFour

/-!
# Checks for forms of half-integral weight on `Γ₁(4)`

These checks use `TauCeti.HalfIntegralForm.finrank_Gamma1_four`, which transfers the dimension
formula from `Γ₀(4)` through the level-four restriction equivalence.

* Every form of weight `1/2` on `Γ₁(4)` is a multiple of `θ`: the space has dimension `1` and
  `θ ≠ 0`.
* The forms of weight `5/2` on `Γ₁(4)` form a space of dimension `2`, as on `Γ₀(4)`.

-/

public section

open CongruenceSubgroup
open scoped MatrixGroups

namespace TauCeti.Examples.HalfIntegralGammaOneFour

open HalfIntegralForm

/-- Every form of weight `1/2` on `Γ₁(4)` is a multiple of `θ`. -/
theorem exists_eq_smul_theta (f : HalfIntegralForm 0 (Gamma1 4)) :
    ∃ c : ℂ, c • (thetaPow 0 : HalfIntegralForm 0 (Gamma1 4)) = f :=
  (finrank_eq_one_iff_of_ne_zero' _ (thetaPow_ne_zero 0)).mp (finrank_Gamma1_four 0) f

/-- The forms of weight `5/2` on `Γ₁(4)` form a space of dimension `2`. -/
theorem finrank_five_halves : Module.finrank ℂ (HalfIntegralForm 2 (Gamma1 4)) = 2 :=
  finrank_Gamma1_four 2

end TauCeti.Examples.HalfIntegralGammaOneFour
