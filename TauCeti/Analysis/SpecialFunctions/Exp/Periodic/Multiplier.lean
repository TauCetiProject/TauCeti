/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Exp.Periodic

/-!
# Distinct Floquet multipliers `exp (± π i ν)`

For a characteristic exponent `ν` of a `π`-periodic equation (Hill's or Mathieu's), the Floquet
multipliers of the exponents `ν` and `-ν` are `exp (π i ν)` and `exp (-π i ν)`. They are
distinct exactly when `ν` is not an integer; this file records the direction used to build a
fundamental pair of Floquet solutions, as a consequence of `Complex.exp_ne_exp_neg`.

## Main declarations

* `Complex.exp_pi_mul_I_mul_ne_exp_pi_mul_I_mul_neg`: `exp (π i ν) ≠ exp (π i (-ν))` for
  `ν ∉ ℤ`.
-/

public section

open Real

namespace Complex

/-- The Floquet multipliers `exp (π i ν)` and `exp (π i (-ν))` differ when `ν` is not an
integer. -/
theorem exp_pi_mul_I_mul_ne_exp_pi_mul_I_mul_neg {ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n) :
    cexp (π * I * ν) ≠ cexp (π * I * -ν) := by
  simpa [mul_neg] using exp_ne_exp_neg (z := π * I * ν) fun n hn ↦
    hν n (mul_left_cancel₀ (mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) I_ne_zero)
      (hn.trans (mul_comm _ _)))

end Complex
