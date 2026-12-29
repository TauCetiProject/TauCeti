/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.RingTheory.Valuation.Discrete.Order
import Mathlib.RingTheory.KrullDimension.PID
import TauCeti.RingTheory.Valuation.Discrete.Basic
import TauCeti.RingTheory.Valuation.Independent.Basic
import TauCeti.RingTheory.Valuation.Surjective

/-!
# Multiplicative `p`-adic valuations on `ℚ` and `ℚ_[p]`; `p`-adic norms

Mathlib's multiplicative valuation `Rat.padicValuation p : Valuation ℚ ℤᵐ⁰` sends a nonzero
rational number `x` to `WithZero.exp (-padicValRat p x)`. This file records that formula and the
resulting comparison of the two valuations: on nonzero rational numbers, `Rat.padicValuation p`
reverses the order of `padicValRat p`. On `ℚ_[p]`, Mathlib's multiplicative valuation
`Padic.mulValuation` induces the same non-strict order as the norm, complementing Mathlib's
comparisons of strict inequalities. It also records, for `x ∈ ℚ_p`, when `p^N x` lies in `ℤ_p`
in terms of the norm of `x`.

## Main results

* `Rat.padicValuation p` is a nontrivial valuation, as an instance.
* `Rat.padicValuation_of_ne_zero`: `Rat.padicValuation p x = WithZero.exp (-padicValRat p x)`
  for `x ≠ 0`.
* `Rat.ord_padicValuation`: the order function of `Rat.padicValuation p` is `padicValRat p`.
* `Rat.padicValuation_le_padicValuation_iff`, `Rat.padicValuation_lt_padicValuation_iff`: for
  nonzero `x` and `y`, `Rat.padicValuation p x ≤ Rat.padicValuation p y` exactly when
  `padicValRat p y ≤ padicValRat p x`, and likewise for the strict order.
* `Rat.codisjoint_valuationSubring_padicValuation`: for distinct primes `p` and `q`, the `p`-adic
  and `q`-adic valuations of `ℚ` are independent.
* `Padic.norm_le_zpow_iff_mulValuation_le_exp`: `‖x‖ ≤ p ^ m` exactly when
  `Padic.mulValuation x ≤ exp m`, with the bound-one case `Padic.mulValuation_le_one_iff`.
* `Padic.mulValuation_ratCast_of_ne_zero`: `Padic.mulValuation q = exp (-padicValRat p q)` for a
  nonzero rational number `q`.
* `Padic.norm_le_norm_iff_mulValuation_le`: `‖x‖ ≤ ‖y‖` exactly when
  `Padic.mulValuation x ≤ Padic.mulValuation y`.
* `Padic.norm_p_zpow_mul_le_one_iff`: `p^N x ∈ ℤ_p` exactly when `‖x‖ ≤ p^N`.
-/

public section

namespace Rat

variable {p : ℕ} [Fact p.Prime] {x y : ℚ}

/-- The `p`-adic valuation of `ℚ` is nontrivial. -/
instance : (padicValuation p).IsNontrivial :=
  Valuation.isNontrivial_of_surjective (surjective_padicValuation p)

/-- The multiplicative `p`-adic valuation of a nonzero rational number `x` is
`WithZero.exp (-padicValRat p x)`. -/
theorem padicValuation_of_ne_zero (hx : x ≠ 0) :
    padicValuation p x = WithZero.exp (-padicValRat p x) := by
  simp [padicValuation, hx]

/-- The order function of the `p`-adic valuation of `ℚ` is `padicValRat p`. -/
@[simp]
theorem ord_padicValuation (x : ℚ) : (padicValuation p).ord x = padicValRat p x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [Valuation.ord_def, padicValuation_of_ne_zero hx, WithZero.log_exp, neg_neg]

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

/-- The `p`-adic and `q`-adic valuations of `ℚ` are independent for `p ≠ q`: no valuation subring
other than `ℚ` contains both valuation subrings. -/
theorem codisjoint_valuationSubring_padicValuation {q : ℕ} [Fact q.Prime] (hpq : p ≠ q) :
    Codisjoint (padicValuation p).valuationSubring (padicValuation q).valuationSubring := by
  have := Valuation.IsRankOneDiscrete.of_surjective (surjective_padicValuation p)
  refine ValuationSubring.codisjoint_of_not_le fun hle ↦ ?_
  -- `p⁻¹` is integral at `q` and not at `p`.
  have hmem (r : ℕ) [Fact r.Prime] :
      (p : ℚ)⁻¹ ∈ (padicValuation r).valuationSubring ↔ ¬r ∣ p := by
    rw [Valuation.mem_valuationSubring_iff, padicValuation_le_one_iff,
      inv_natCast_den_of_pos (Fact.out : p.Prime).pos]
  have hq : ¬q ∣ p := (Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).not.mpr hpq.symm
  exact (hmem p).mp (hle ((hmem q).mpr hq)) dvd_rfl

end Rat

namespace Padic

open WithZero

variable {p : ℕ} [hp : Fact p.Prime] {x y : ℚ_[p]}

/-- A `p`-adic number has norm at most `p ^ m` exactly when its multiplicative valuation is at
most `exp m`; the non-strict companion of `Padic.norm_lt_zpow_iff_mulValuation_lt_exp`. -/
theorem norm_le_zpow_iff_mulValuation_le_exp {m : ℤ} :
    ‖x‖ ≤ (p : ℝ) ^ m ↔ mulValuation x ≤ exp m := by
  have h1p : (1 : ℝ) < p := mod_cast hp.out.one_lt
  by_cases hx : x = 0
  · simpa [hx] using (zpow_pos (by positivity : (0 : ℝ) < p) m).le
  · rw [norm_eq_zpow_neg_valuation hx, zpow_le_zpow_iff_right₀ h1p, mulValuation_toFun,
      ite_eq_right hx, exp_le_exp]

/-- The multiplicative `p`-adic valuation on `ℚ_[p]` of a nonzero rational number `q` is
`exp (-padicValRat p q)`. -/
theorem mulValuation_ratCast_of_ne_zero {q : ℚ} (hq : q ≠ 0) :
    mulValuation (q : ℚ_[p]) = exp (-padicValRat p q) := by
  rw [mulValuation_toFun, ite_eq_right (Rat.cast_ne_zero.mpr hq), valuation_ratCast]

/-- A `p`-adic number has multiplicative valuation at most one exactly when its norm is at most
one. -/
theorem mulValuation_le_one_iff : mulValuation x ≤ 1 ↔ ‖x‖ ≤ 1 := by
  simpa only [zpow_zero, exp_zero] using (norm_le_zpow_iff_mulValuation_le_exp (m := 0)).symm

/-- The norm and the multiplicative `p`-adic valuation induce the same non-strict order on
`ℚ_[p]`; the non-strict companion of `Padic.norm_lt_norm_iff_mulValuation_lt`. -/
theorem norm_le_norm_iff_mulValuation_le : ‖x‖ ≤ ‖y‖ ↔ mulValuation x ≤ mulValuation y :=
  le_iff_le_iff_lt_iff_lt.2 norm_lt_norm_iff_mulValuation_lt

/-- `p^N x` lies in `ℤ_p` exactly when `‖x‖ ≤ p^N`. -/
theorem norm_p_zpow_mul_le_one_iff {N : ℤ} :
    ‖(p : ℚ_[p]) ^ N * x‖ ≤ 1 ↔ ‖x‖ ≤ (p : ℝ) ^ N := by
  rw [norm_mul, norm_p_zpow, zpow_neg,
    inv_mul_le_iff₀ (zpow_pos (Nat.cast_pos.2 hp.out.pos) N), mul_one]

end Padic
