/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Derivative.Serre.Iterate

import TauCeti.NumberTheory.ModularForms.Derivative.Basic

/-!
# Exponential growth of Serre iterates

Changing-weight Serre iteration preserves uniform exponential bounds at imaginary infinity,
including bounds with negative rates.
-/

public noncomputable section

open Asymptotics UpperHalfPlane
open scoped Manifold

namespace TauCeti

/-- Changing-weight Serre iteration preserves a uniform exponential bound at imaginary
infinity with the original rate. -/
theorem serreIter_isBigO_exp (k : ℂ) (n : ℕ) {f : ℍ → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) f) {C : ℝ}
    (hgrowth : f =O[UpperHalfPlane.atImInfty] fun z => Real.exp (C * z.im)) :
    serreIter k n f =O[UpperHalfPlane.atImInfty]
      fun z => Real.exp (C * z.im) := by
  induction n with
  | zero => simpa using hgrowth
  | succ n ih =>
      rw [serreIter_succ]
      exact isBigO_exp_serreDerivative (k + 2 * n) (mdifferentiable_serreIter hf k n) ih

end TauCeti
