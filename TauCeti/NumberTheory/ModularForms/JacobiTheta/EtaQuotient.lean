/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.DedekindEta.Quotient
public import TauCeti.NumberTheory.ModularForms.JacobiTheta.Product

/-!
# Jacobi theta as a Dedekind eta quotient

This file expresses `jacobiTheta (2 * τ)` on the upper half-plane as a level-four Dedekind eta
quotient `ModularForm.etaQuotient 4 thetaEtaExp τ` of weight `1 / 2`.

## Main definitions

* `TauCeti.thetaEtaExp`: the level-4 eta-quotient exponent vector for `jacobiTheta (2 * z)`
  (`5` at `2` and `-2` elsewhere, in particular at `1` and `4`).

## Main results

* `TauCeti.thetaEtaExp_def`, `TauCeti.thetaEtaExp_one`, `TauCeti.thetaEtaExp_two`,
  `TauCeti.thetaEtaExp_four`: values of `thetaEtaExp`.
* `TauCeti.sum_thetaEtaExp`, `TauCeti.prod_zpow_thetaEtaExp`: divisor-4 sum (`1`) and
  `thetaEtaExp`-weighted product expansion.
* `TauCeti.jacobiTheta_two_mul_eq_etaQuotient`:
  `jacobiTheta (2 * τ) = ModularForm.etaQuotient 4 thetaEtaExp τ` for `0 < τ.im`.
-/

public section

open scoped ModularForm

namespace TauCeti

/-- The level-4 eta-quotient exponent vector for
`θ(z) = jacobiTheta (2 * z) = η(2z)⁵ / (η(z)² η(4z)²)`: it sends `2` to `5` and every other
natural number (in particular `1` and `4`) to `-2`. -/
def thetaEtaExp : ℕ → ℤ := fun δ ↦ if δ = 2 then 5 else -2

/-- Value of `TauCeti.thetaEtaExp` at every natural index `δ : ℕ`: `5` at `δ = 2` and `-2` at
every `δ ≠ 2`. -/
theorem thetaEtaExp_def (δ : ℕ) :
    thetaEtaExp δ = if δ = 2 then 5 else -2 :=
  (rfl)

/-- `thetaEtaExp 1 = -2`. -/
@[simp]
theorem thetaEtaExp_one : thetaEtaExp 1 = -2 := by
  decide

/-- `thetaEtaExp 2 = 5`. -/
@[simp]
theorem thetaEtaExp_two : thetaEtaExp 2 = 5 := by
  decide

/-- `thetaEtaExp 4 = -2`. -/
@[simp]
theorem thetaEtaExp_four : thetaEtaExp 4 = -2 := by
  decide

/-- The values of `thetaEtaExp` over the divisors of `4` sum to `1`, corresponding to weight
`1 / 2`. -/
theorem sum_thetaEtaExp : ∑ δ ∈ (4 : ℕ).divisors, thetaEtaExp δ = 1 := by
  decide

/-- Expanding a `thetaEtaExp`-weighted product over the divisors of `4`. -/
theorem prod_zpow_thetaEtaExp {G : Type*} [DivisionCommMonoid G] (f : ℕ → G) :
    ∏ δ ∈ (4 : ℕ).divisors, f δ ^ thetaEtaExp δ = f 2 ^ 5 / (f 1 ^ 2 * f 4 ^ 2) := by
  have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
  rw [h4, Nat.prod_divisors_prime_pow Nat.prime_two,
    Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
  simp only [pow_zero, pow_one, Nat.reducePow, thetaEtaExp_one, thetaEtaExp_two, thetaEtaExp_four,
    zpow_neg, zpow_ofNat, div_eq_mul_inv, mul_inv]
  ac_rfl

/-- For `τ` in the upper half-plane, `jacobiTheta (2 * τ)` equals the level-4 eta quotient
`ModularForm.etaQuotient 4 thetaEtaExp τ`. -/
theorem jacobiTheta_two_mul_eq_etaQuotient {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta (2 * τ) = ModularForm.etaQuotient 4 thetaEtaExp τ := by
  rw [jacobiTheta_two_mul_eq_eta_div hτ, ModularForm.etaQuotient_apply, prod_zpow_thetaEtaExp]
  simp

end TauCeti
