/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
public import TauCeti.NumberTheory.ModularForms.DedekindEta.Quotient
public import TauCeti.NumberTheory.ModularForms.JacobiTheta.Product
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.Analysis.Complex.Periodic.Basic

/-!
# Jacobi theta as a Dedekind eta quotient

This file expresses `jacobiTheta (2 * τ)` on the upper half-plane as the Dedekind eta quotient
`η(2τ)⁵ / (η(τ)² η(4τ)²)`, i.e., `ModularForm.etaQuotient 4 thetaEtaExp τ` of weight `1 / 2`.

## Main definitions

* `TauCeti.thetaEtaExp`: the level-4 eta-quotient exponent vector (`ℕ →₀ ℤ`) for
  `jacobiTheta (2 * z)`, supported on `{1, 2, 4}` with values `-2` at `1` and `4`, and `5` at `2`.

## Main results

* `TauCeti.thetaEtaExp_def`, `TauCeti.support_thetaEtaExp`, `TauCeti.thetaEtaExp_one`,
  `TauCeti.thetaEtaExp_two`, `TauCeti.thetaEtaExp_four`: values and support of `thetaEtaExp`.
* `TauCeti.sum_mul_thetaEtaExp`, `TauCeti.sum_thetaEtaExp`, `TauCeti.prod_zpow_thetaEtaExp`:
  divisor-4 weighted sum, exponent sum (`1`), and `thetaEtaExp`-weighted product expansion.
* `TauCeti.jacobiTheta_two_mul_eq_eta_div`:
  `jacobiTheta (2 * τ) = η (2 * τ) ^ 5 / (η τ ^ 2 * η (4 * τ) ^ 2)` for `0 < τ.im`.
* `TauCeti.jacobiTheta_two_mul_eq_etaQuotient`:
  `jacobiTheta (2 * τ) = ModularForm.etaQuotient 4 thetaEtaExp τ` for `0 < τ.im`.
-/

public section

open Complex
open scoped ModularForm Real UpperHalfPlane

namespace TauCeti

/-- The level-4 eta-quotient exponent vector for
`θ(z) = jacobiTheta (2 * z) = η(2z)⁵ / (η(z)² η(4z)²)`: the finitely supported map with support
`{1, 2, 4}` sending `1` and `4` to `-2`, `2` to `5`, and every other natural number to `0`. -/
noncomputable def thetaEtaExp : ℕ →₀ ℤ :=
  Finsupp.single 1 (-2) + Finsupp.single 2 5 + Finsupp.single 4 (-2)

/-- Value of `TauCeti.thetaEtaExp` at every natural index `δ : ℕ`: `5` at `δ = 2`, `-2` at
`δ = 1` or `δ = 4`, and `0` elsewhere. -/
theorem thetaEtaExp_def (δ : ℕ) :
    thetaEtaExp δ = if δ = 2 then 5 else if δ = 1 ∨ δ = 4 then -2 else 0 := by
  simp only [thetaEtaExp, Finsupp.add_apply, Finsupp.single_apply]
  split_ifs <;> omega

/-- The support of `thetaEtaExp` is `{1, 2, 4}`. -/
@[simp]
theorem support_thetaEtaExp : thetaEtaExp.support = {1, 2, 4} := by
  ext δ
  simp only [Finsupp.mem_support_iff, thetaEtaExp_def, Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> omega

/-- `thetaEtaExp 1 = -2`. -/
@[simp]
theorem thetaEtaExp_one : thetaEtaExp 1 = -2 := by
  simp [thetaEtaExp_def]

/-- `thetaEtaExp 2 = 5`. -/
@[simp]
theorem thetaEtaExp_two : thetaEtaExp 2 = 5 := by
  simp [thetaEtaExp_def]

/-- `thetaEtaExp 4 = -2`. -/
@[simp]
theorem thetaEtaExp_four : thetaEtaExp 4 = -2 := by
  simp [thetaEtaExp_def]

private theorem divisors_four : (4 : ℕ).divisors = {1, 2, 4} := by decide

/-- Expanding a `thetaEtaExp`-weighted sum over the divisors of `4`. -/
theorem sum_mul_thetaEtaExp {R : Type*} [NonAssocRing R] (f : ℕ → R) :
    ∑ δ ∈ (4 : ℕ).divisors, (thetaEtaExp δ : R) * f δ = 5 * f 2 - 2 * f 1 - 2 * f 4 := by
  rw [divisors_four, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp only [thetaEtaExp_one, thetaEtaExp_two, thetaEtaExp_four, Int.cast_neg, Int.cast_ofNat,
    neg_mul]
  abel

/-- The values of `thetaEtaExp` over the divisors of `4` sum to `1`, corresponding to weight
`1 / 2`. -/
theorem sum_thetaEtaExp : ∑ δ ∈ (4 : ℕ).divisors, thetaEtaExp δ = 1 := by
  simpa using sum_mul_thetaEtaExp (fun _ ↦ (1 : ℤ))

/-- Expanding a `thetaEtaExp`-weighted product over the divisors of `4`. -/
theorem prod_zpow_thetaEtaExp {G : Type*} [DivisionCommMonoid G] (f : ℕ → G) :
    ∏ δ ∈ (4 : ℕ).divisors, f δ ^ thetaEtaExp δ = f 2 ^ 5 / (f 1 ^ 2 * f 4 ^ 2) := by
  rw [divisors_four, Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
  simp only [thetaEtaExp_one, thetaEtaExp_two, thetaEtaExp_four, zpow_neg, zpow_ofNat,
    div_eq_mul_inv, mul_inv]
  ac_rfl

/-- **Theta as a Dedekind eta quotient**: for `τ` in the upper half-plane,
`jacobiTheta (2 * τ) = η(2τ)⁵ / (η(τ)² η(4τ)²)`. -/
theorem jacobiTheta_two_mul_eq_eta_div {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta (2 * τ) = η (2 * τ) ^ 5 / (η τ ^ 2 * η (4 * τ) ^ 2) := by
  set s := cexp (2 * π * I * τ)
  have h2τ : 0 < (2 * τ).im := by simpa using mul_pos two_pos hτ
  have h4τ : 0 < (4 * τ).im := by simpa using mul_pos (by norm_num : (0 : ℝ) < 4) hτ
  have hs : ‖s‖ < 1 := by
    simpa [s, mul_assoc, mul_left_comm] using
      TauCeti.Periodic.norm_exp_pi_mul_I_mul_lt_one_iff.mpr h2τ
  have hpi : π * I * (2 * τ) = 2 * π * I * τ := by ring
  have hs2 : cexp (2 * π * I * (2 * τ)) = s ^ 2 := by
    simpa [s, hpi] using Complex.exp_two_pi_mul_I_mul_eq_exp_pi_mul_I_mul_sq (2 * τ)
  have hθ : jacobiTheta (2 * τ) =
      (∏' n : ℕ, (1 + s ^ (2 * n + 1))) ^ 2 * ∏' n : ℕ, (1 - (s ^ 2) ^ (n + 1)) := by
    rw [jacobiTheta_eq_tprod h2τ, hpi, hs2]
  have hη2 : η (2 * τ) = cexp (π * I * τ / 12) * η τ *
      ((∏' n : ℕ, (1 + s ^ (2 * n + 1))) * ∏' n : ℕ, (1 + (s ^ 2) ^ (n + 1))) := by
    rw [ModularForm.eta_two_mul hτ, tprod_one_add_pow_eq_tprod_one_add_pow_odd_mul hs]
  have hη4 : η (4 * τ) =
      cexp (π * I * τ / 6) * η (2 * τ) * ∏' n : ℕ, (1 + (s ^ 2) ^ (n + 1)) := by
    have h4 : (4 : ℂ) * τ = 2 * (2 * τ) := by ring
    have hpi6 : π * I * (2 * τ) / 12 = π * I * τ / 6 := by ring
    rw [h4, ModularForm.eta_two_mul h2τ, hs2, hpi6]
  have hη2_prod : η (2 * τ) = cexp (π * I * τ / 6) * ∏' n : ℕ, (1 - (s ^ 2) ^ (n + 1)) := by
    have hpi24 : 2 * π * I * (2 * τ) / 24 = π * I * τ / 6 := by ring
    rw [ModularForm.eta_eq_exp_mul_tprod, hs2, hpi24]
  have hexp : cexp (π * I * τ / 12) ^ 2 = cexp (π * I * τ / 6) := by
    rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  refine eq_div_of_mul_eq (mul_ne_zero (pow_ne_zero 2 (_root_.ModularForm.eta_ne_zero hτ))
    (pow_ne_zero 2 (_root_.ModularForm.eta_ne_zero h4τ))) ?_
  calc
    jacobiTheta (2 * τ) * (η τ ^ 2 * η (4 * τ) ^ 2)
      = ((∏' n : ℕ, (1 + s ^ (2 * n + 1))) ^ 2 * ∏' n : ℕ, (1 - (s ^ 2) ^ (n + 1))) *
          (η τ ^ 2 * (cexp (π * I * τ / 6) * η (2 * τ) *
            ∏' n : ℕ, (1 + (s ^ 2) ^ (n + 1))) ^ 2) := by rw [hθ, hη4]
    _ = ((cexp (π * I * τ / 12) * η τ * ((∏' n : ℕ, (1 + s ^ (2 * n + 1))) *
            ∏' n : ℕ, (1 + (s ^ 2) ^ (n + 1)))) ^ 2 * η (2 * τ) ^ 2) *
          (cexp (π * I * τ / 6) * ∏' n : ℕ, (1 - (s ^ 2) ^ (n + 1))) := by rw [← hexp]; ring
    _ = η (2 * τ) ^ 5 := by rw [← hη2, ← hη2_prod]; ring

/-- For `τ` in the upper half-plane, `jacobiTheta (2 * τ)` equals the level-4 eta quotient
`ModularForm.etaQuotient 4 thetaEtaExp τ`. -/
theorem jacobiTheta_two_mul_eq_etaQuotient {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta (2 * τ) = ModularForm.etaQuotient 4 thetaEtaExp τ := by
  rw [jacobiTheta_two_mul_eq_eta_div hτ, ModularForm.etaQuotient_apply, prod_zpow_thetaEtaExp]
  simp

end TauCeti
