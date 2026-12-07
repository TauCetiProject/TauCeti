/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicNumbers

/-!
# Multiplicative `p`-adic valuations on `ℚ` and `ℚ_[p]`

Mathlib's multiplicative valuation `Rat.padicValuation p : Valuation ℚ ℤᵐ⁰` sends a nonzero
rational number `x` to `WithZero.exp (-padicValRat p x)`. This file records that formula and the
resulting comparison of the two valuations: on nonzero rational numbers, `Rat.padicValuation p`
reverses the order of `padicValRat p`. On `ℚ_[p]`, Mathlib's multiplicative valuation
`Padic.mulValuation` induces the same non-strict order as the norm.

## Main results

* `Rat.padicValuation_of_ne_zero`: `Rat.padicValuation p x = WithZero.exp (-padicValRat p x)`
  for `x ≠ 0`.
* `Rat.padicValuation_le_padicValuation_iff`, `Rat.padicValuation_lt_padicValuation_iff`: for
  nonzero `x` and `y`, `Rat.padicValuation p x ≤ Rat.padicValuation p y` exactly when
  `padicValRat p y ≤ padicValRat p x`, and likewise for the strict order.
* `TauCeti.Padic.norm_le_norm_iff_mulValuation_le`: `‖x‖ ≤ ‖y‖` exactly when
  `Padic.mulValuation x ≤ Padic.mulValuation y`.
* `TauCeti.Padic.mulValuation_le_one_iff`: a `p`-adic number has multiplicative valuation at most
  one exactly when its norm is at most one.
-/

public section

namespace Rat

variable {p : ℕ} [Fact p.Prime] {x y : ℚ}

/-- The multiplicative `p`-adic valuation of a nonzero rational number `x` is
`WithZero.exp (-padicValRat p x)`. -/
theorem padicValuation_of_ne_zero (hx : x ≠ 0) :
    padicValuation p x = WithZero.exp (-padicValRat p x) := by
  simp [padicValuation, hx]

/-- On nonzero rational numbers, the multiplicative `p`-adic valuation reverses the order of
`padicValRat p`. -/
theorem padicValuation_le_padicValuation_iff (hx : x ≠ 0) (hy : y ≠ 0) :
    padicValuation p x ≤ padicValuation p y ↔ padicValRat p y ≤ padicValRat p x := by
  rw [padicValuation_of_ne_zero hx, padicValuation_of_ne_zero hy, WithZero.exp_le_exp,
    neg_le_neg_iff]

/-- On nonzero rational numbers, the multiplicative `p`-adic valuation reverses the strict order
of `padicValRat p`. -/
theorem padicValuation_lt_padicValuation_iff (hx : x ≠ 0) (hy : y ≠ 0) :
    padicValuation p x < padicValuation p y ↔ padicValRat p y < padicValRat p x := by
  rw [padicValuation_of_ne_zero hx, padicValuation_of_ne_zero hy, WithZero.exp_lt_exp,
    neg_lt_neg_iff]

end Rat

namespace TauCeti.Padic

variable {p : ℕ} [Fact p.Prime]

/-- The norm and the multiplicative `p`-adic valuation induce the same non-strict order on
`ℚ_[p]`. -/
theorem norm_le_norm_iff_mulValuation_le {x y : ℚ_[p]} :
    ‖x‖ ≤ ‖y‖ ↔ Padic.mulValuation x ≤ Padic.mulValuation y :=
  le_iff_le_iff_lt_iff_lt.2 Padic.norm_lt_norm_iff_mulValuation_lt

/-- A `p`-adic number has multiplicative `p`-adic valuation at most one exactly when its norm is at
most one. -/
theorem mulValuation_le_one_iff {x : ℚ_[p]} : Padic.mulValuation x ≤ 1 ↔ ‖x‖ ≤ 1 := by
  simpa only [norm_one, map_one] using (norm_le_norm_iff_mulValuation_le (x := x) (y := 1)).symm

end TauCeti.Padic
