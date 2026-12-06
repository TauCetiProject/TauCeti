/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Interval integrals of complex powers

For positive endpoints, the integral of a complex power with exponent `-s` is a
difference of endpoint powers divided by `1 - s` when `s ≠ 1`.
-/

public section

namespace TauCeti

/-- The integral of `t ^ (-s)` between positive real endpoints, for `s ≠ 1`. -/
theorem integral_cpow_neg_of_pos {a b : ℝ} {s : ℂ} (ha : 0 < a) (hb : 0 < b) (hs : s ≠ 1) :
    (∫ t in a..b, (t : ℂ) ^ (-s)) =
      ((b : ℂ) ^ (1 - s) - (a : ℂ) ^ (1 - s)) / (1 - s) := by
  have h0 : (0 : ℝ) ∉ Set.uIcc a b := fun h ↦ (lt_min ha hb).not_ge h.1
  rw [integral_cpow (Or.inr ⟨neg_injective.ne hs, h0⟩), neg_add_eq_sub]

end TauCeti
