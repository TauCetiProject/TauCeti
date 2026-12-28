/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.SpecialFunctions.QuintupleProduct

/-!
# Checks for the quintuple product identity

At `z = 1` the two factors `(q z²; q²)_∞` and `(q / z²; q²)_∞` of the quintuple product coincide, so
the product contains the square of `(q; q²)_∞`. The terms `n = 0, 1, -1` of the series add up to
`2 - 2q - 2q²`, which fixes the signs and exponents of `TauCeti.hasSum_quintupleProduct` on both
sides of `n = 0`.
-/

public section

namespace TauCeti

/-- At `z = 1` the factor `(q; q²)_∞` of the quintuple product occurs twice. -/
example {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℤ ↦ (-1) ^ n * q ^ (n * (3 * n - 1) / 2) * (1 + q ^ n))
      ((∏' j : ℕ, (1 - q ^ (j + 1)) * (1 + q ^ j) * (1 + q * q ^ j)) *
        ∏' j : ℕ, (1 - q * (q ^ 2) ^ j) ^ 2) := by
  simpa [sq] using hasSum_quintupleProduct hq one_ne_zero

/-- At `z = 1` the terms `n = 0, 1, -1` of the quintuple product series are `2 - 2q - 2q²`. -/
example {q : ℂ} (hq₀ : q ≠ 0) :
    ∑ n ∈ ({0, 1, -1} : Finset ℤ), (-1) ^ n * q ^ (n * (3 * n - 1) / 2) * (1 + q ^ n) =
      2 - 2 * q - 2 * q ^ 2 := by
  have h : ((-1 : ℤ) * (3 * -1 - 1) / 2) = 2 := by norm_num
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, h]
  norm_num
  field_simp
  ring

end TauCeti
