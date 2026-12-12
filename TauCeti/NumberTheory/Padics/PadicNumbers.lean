/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicNumbers

/-!
# The multiplicative `p`-adic valuation on `ℚ` and `padicValRat`; `p`-adic norms

Mathlib's multiplicative valuation `Rat.padicValuation p : Valuation ℚ ℤᵐ⁰` sends a nonzero
rational number `x` to `WithZero.exp (-padicValRat p x)`. This file records that formula and the
resulting comparison of the two valuations: on nonzero rational numbers, `Rat.padicValuation p`
reverses the order of `padicValRat p`. It also records, for `x ∈ ℚ_p`, when `p^N x` lies in `ℤ_p`
in terms of the norm of `x`.

## Main results

* `Rat.padicValuation_of_ne_zero`: `Rat.padicValuation p x = WithZero.exp (-padicValRat p x)`
  for `x ≠ 0`.
* `Rat.padicValuation_le_padicValuation_iff`, `Rat.padicValuation_lt_padicValuation_iff`: for
  nonzero `x` and `y`, `Rat.padicValuation p x ≤ Rat.padicValuation p y` exactly when
  `padicValRat p y ≤ padicValRat p x`, and likewise for the strict order.
* `Padic.norm_p_zpow_mul_le_one_iff`: `p^N x ∈ ℤ_p` exactly when `‖x‖ ≤ p^N`.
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

namespace Padic

variable {p : ℕ} [Fact p.Prime]

/-- `p^N x` lies in `ℤ_p` exactly when `‖x‖ ≤ p^N`. -/
theorem norm_p_zpow_mul_le_one_iff {N : ℤ} {x : ℚ_[p]} :
    ‖(p : ℚ_[p]) ^ N * x‖ ≤ 1 ↔ ‖x‖ ≤ (p : ℝ) ^ N := by
  rw [norm_mul, norm_p_zpow, zpow_neg,
    inv_mul_le_iff₀ (zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) N), mul_one]

end Padic
