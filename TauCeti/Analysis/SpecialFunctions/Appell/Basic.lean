/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# The coefficients of the Appell series

The four Appell functions are the double series `∑_{m,n} c_{m,n} xᵐ yⁿ` (DLMF 16.13.1–16.13.4)
with the classical coefficients

* `F₁(α; β, β′; γ; x, y)`: `(α)_{m+n} (β)ₘ (β′)ₙ / ((γ)_{m+n} m! n!)`,
* `F₂(α; β, β′; γ, γ′; x, y)`: `(α)_{m+n} (β)ₘ (β′)ₙ / ((γ)ₘ (γ′)ₙ m! n!)`,
* `F₃(α, α′; β, β′; γ; x, y)`: `(α)ₘ (α′)ₙ (β)ₘ (β′)ₙ / ((γ)_{m+n} m! n!)`,
* `F₄(α, β; γ, γ′; x, y)`: `(α)_{m+n} (β)_{m+n} / ((γ)ₘ (γ′)ₙ m! n!)`.

This file defines the coefficients of the regularized functions `𝐅₁ = F₁/Γ(γ)`,
`𝐅₂ = F₂/(Γ(γ) Γ(γ′))`, `𝐅₃ = F₃/Γ(γ)` and `𝐅₄ = F₄/(Γ(γ) Γ(γ′))`, in which every Pochhammer
symbol `(γ)ₖ` of a bottom parameter is replaced by `Γ(γ + k)` in the form `Γ(γ + k)⁻¹`. They are
defined for all complex parameters, the bottom ones included at the poles of `Γ`.

## Main definitions

* `Complex.appellF1Coeff`, `Complex.appellF2Coeff`, `Complex.appellF3Coeff`,
  `Complex.appellF4Coeff`: the coefficients of `xᵐ yⁿ` in `𝐅₁`, `𝐅₂`, `𝐅₃`, `𝐅₄`.

## Main results

* `Complex.gamma_mul_appellF1Coeff` and its analogues: when no bottom parameter lies in
  `{0, −1, −2, …}`, the Gamma factors times the regularized coefficient are the classical
  coefficient.
* `Complex.appellF1Coeff_recurrence_left`, `Complex.appellF1Coeff_recurrence_right` and their
  analogues: the recurrences of the coefficients in `m` and in `n`, for all parameters, for
  example `(m + 1)(γ + m + n) c_{m+1,n} = (α + m + n)(β + m) c_{m,n}` for `𝐅₁`. The ratios
  `c_{m+1,n}/c_{m,n}` and `c_{m,n+1}/c_{m,n}` are rational in `m` and `n`, which is Horn's
  definition of a hypergeometric series in two variables.
* `Complex.appellF1Coeff_swap` and its analogues: exchanging the two variables.

## Implementation notes

The recurrences hold at the poles too, because `Γ(s)⁻¹ = s Γ(s + 1)⁻¹` for every `s`
(`Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one`). The recurrences in `m` follow the
first-index recurrences `appellF1Coeff_recurrence_left` … `appellF4Coeff_recurrence_left` of
`DLMF/GeneralizedHypergeometric/Appell/SeriesAndDifferentialEquations.lean` in B. Braams'
lean-DLMF (Apache-2.0), which are stated for the classical coefficients; the recurrences in `n`
come from them by the exchange of the variables, as there.

## References

* NIST *Digital Library of Mathematical Functions*, 16.13.1–16.13.4,
  <https://dlmf.nist.gov/16.13>.
* K. Aomoto and M. Kita, *Theory of Hypergeometric Functions*, Springer, 2011, §3.1.
-/

public section

noncomputable section

open Polynomial
open scoped Nat

namespace Complex

/-- The coefficient of `xᵐ yⁿ` in the regularized Appell function `𝐅₁(α; β, β′; γ; x, y)`:
`(α)_{m+n} (β)ₘ (β′)ₙ Γ(γ + m + n)⁻¹ / (m! n!)`. -/
def appellF1Coeff (a b b' c : ℂ) (m n : ℕ) : ℂ :=
  (ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b * (ascPochhammer ℂ n).eval b' *
    (Gamma (c + (m + n : ℕ)))⁻¹ / (m ! * n ! : ℂ)

theorem appellF1Coeff_def (a b b' c : ℂ) (m n : ℕ) :
    appellF1Coeff a b b' c m n =
      (ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b *
        (ascPochhammer ℂ n).eval b' * (Gamma (c + (m + n : ℕ)))⁻¹ / (m ! * n ! : ℂ) := (rfl)

/-- The coefficient of `xᵐ yⁿ` in the regularized Appell function `𝐅₂(α; β, β′; γ, γ′; x, y)`:
`(α)_{m+n} (β)ₘ (β′)ₙ Γ(γ + m)⁻¹ Γ(γ′ + n)⁻¹ / (m! n!)`. -/
def appellF2Coeff (a b b' c c' : ℂ) (m n : ℕ) : ℂ :=
  (ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b * (ascPochhammer ℂ n).eval b' *
    (Gamma (c + m))⁻¹ * (Gamma (c' + n))⁻¹ / (m ! * n ! : ℂ)

theorem appellF2Coeff_def (a b b' c c' : ℂ) (m n : ℕ) :
    appellF2Coeff a b b' c c' m n =
      (ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b *
        (ascPochhammer ℂ n).eval b' * (Gamma (c + m))⁻¹ * (Gamma (c' + n))⁻¹ /
          (m ! * n ! : ℂ) := (rfl)

/-- The coefficient of `xᵐ yⁿ` in the regularized Appell function `𝐅₃(α, α′; β, β′; γ; x, y)`:
`(α)ₘ (α′)ₙ (β)ₘ (β′)ₙ Γ(γ + m + n)⁻¹ / (m! n!)`. -/
def appellF3Coeff (a a' b b' c : ℂ) (m n : ℕ) : ℂ :=
  (ascPochhammer ℂ m).eval a * (ascPochhammer ℂ n).eval a' * (ascPochhammer ℂ m).eval b *
    (ascPochhammer ℂ n).eval b' * (Gamma (c + (m + n : ℕ)))⁻¹ / (m ! * n ! : ℂ)

theorem appellF3Coeff_def (a a' b b' c : ℂ) (m n : ℕ) :
    appellF3Coeff a a' b b' c m n =
      (ascPochhammer ℂ m).eval a * (ascPochhammer ℂ n).eval a' * (ascPochhammer ℂ m).eval b *
        (ascPochhammer ℂ n).eval b' * (Gamma (c + (m + n : ℕ)))⁻¹ / (m ! * n ! : ℂ) := (rfl)

/-- The coefficient of `xᵐ yⁿ` in the regularized Appell function `𝐅₄(α, β; γ, γ′; x, y)`:
`(α)_{m+n} (β)_{m+n} Γ(γ + m)⁻¹ Γ(γ′ + n)⁻¹ / (m! n!)`. -/
def appellF4Coeff (a b c c' : ℂ) (m n : ℕ) : ℂ :=
  (ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ (m + n)).eval b * (Gamma (c + m))⁻¹ *
    (Gamma (c' + n))⁻¹ / (m ! * n ! : ℂ)

theorem appellF4Coeff_def (a b c c' : ℂ) (m n : ℕ) :
    appellF4Coeff a b c c' m n =
      (ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ (m + n)).eval b * (Gamma (c + m))⁻¹ *
        (Gamma (c' + n))⁻¹ / (m ! * n ! : ℂ) := (rfl)

/-! ### The classical coefficients -/

/-- Off the poles of `Γ`, `Γ(γ) Γ(γ + k)⁻¹ = 1/(γ)ₖ`. -/
private theorem Gamma_mul_inv_Gamma_add_natCast {c : ℂ} (hc : ∀ k : ℕ, c ≠ -k) (k : ℕ) :
    Gamma c * (Gamma (c + k))⁻¹ = ((ascPochhammer ℂ k).eval c)⁻¹ := by
  rw [Gamma_add_natCast_eq_ascPochhammer_eval_mul hc, mul_inv, mul_left_comm,
    mul_inv_cancel₀ (Gamma_ne_zero hc), mul_one]

/-- The classical coefficient of `F₁` (DLMF 16.13.1): for `γ ∉ {0, −1, −2, …}`,
`Γ(γ)` times the coefficient of `𝐅₁` is `(α)_{m+n} (β)ₘ (β′)ₙ / ((γ)_{m+n} m! n!)`. -/
theorem gamma_mul_appellF1Coeff (a b b' : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c ≠ -k) (m n : ℕ) :
    Gamma c * appellF1Coeff a b b' c m n =
      (ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b *
        (ascPochhammer ℂ n).eval b' / ((ascPochhammer ℂ (m + n)).eval c * m ! * n !) := by
  rw [appellF1Coeff_def, mul_div_assoc', mul_left_comm, Gamma_mul_inv_Gamma_add_natCast hc]
  ring

/-- The classical coefficient of `F₂` (DLMF 16.13.2): for `γ, γ′ ∉ {0, −1, −2, …}`,
`Γ(γ) Γ(γ′)` times the coefficient of `𝐅₂` is `(α)_{m+n} (β)ₘ (β′)ₙ / ((γ)ₘ (γ′)ₙ m! n!)`. -/
theorem gamma_mul_gamma_mul_appellF2Coeff (a b b' : ℂ) {c c' : ℂ} (hc : ∀ k : ℕ, c ≠ -k)
    (hc' : ∀ k : ℕ, c' ≠ -k) (m n : ℕ) :
    Gamma c * Gamma c' * appellF2Coeff a b b' c c' m n =
      (ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b *
        (ascPochhammer ℂ n).eval b' /
          ((ascPochhammer ℂ m).eval c * (ascPochhammer ℂ n).eval c' * m ! * n !) := by
  have h := Gamma_mul_inv_Gamma_add_natCast hc m
  have h' := Gamma_mul_inv_Gamma_add_natCast hc' n
  rw [appellF2Coeff_def]
  linear_combination (norm := ring_nf) ((ascPochhammer ℂ (m + n)).eval a *
    (ascPochhammer ℂ m).eval b * (ascPochhammer ℂ n).eval b' / (m ! * n ! : ℂ)) *
      ((Gamma c' * (Gamma (c' + n))⁻¹) * h + ((ascPochhammer ℂ m).eval c)⁻¹ * h')

/-- The classical coefficient of `F₃` (DLMF 16.13.3): for `γ ∉ {0, −1, −2, …}`,
`Γ(γ)` times the coefficient of `𝐅₃` is `(α)ₘ (α′)ₙ (β)ₘ (β′)ₙ / ((γ)_{m+n} m! n!)`. -/
theorem gamma_mul_appellF3Coeff (a a' b b' : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c ≠ -k) (m n : ℕ) :
    Gamma c * appellF3Coeff a a' b b' c m n =
      (ascPochhammer ℂ m).eval a * (ascPochhammer ℂ n).eval a' * (ascPochhammer ℂ m).eval b *
        (ascPochhammer ℂ n).eval b' / ((ascPochhammer ℂ (m + n)).eval c * m ! * n !) := by
  rw [appellF3Coeff_def, mul_div_assoc', mul_left_comm, Gamma_mul_inv_Gamma_add_natCast hc]
  ring

/-- The classical coefficient of `F₄` (DLMF 16.13.4): for `γ, γ′ ∉ {0, −1, −2, …}`,
`Γ(γ) Γ(γ′)` times the coefficient of `𝐅₄` is `(α)_{m+n} (β)_{m+n} / ((γ)ₘ (γ′)ₙ m! n!)`. -/
theorem gamma_mul_gamma_mul_appellF4Coeff (a b : ℂ) {c c' : ℂ} (hc : ∀ k : ℕ, c ≠ -k)
    (hc' : ∀ k : ℕ, c' ≠ -k) (m n : ℕ) :
    Gamma c * Gamma c' * appellF4Coeff a b c c' m n =
      (ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ (m + n)).eval b /
        ((ascPochhammer ℂ m).eval c * (ascPochhammer ℂ n).eval c' * m ! * n !) := by
  have h := Gamma_mul_inv_Gamma_add_natCast hc m
  have h' := Gamma_mul_inv_Gamma_add_natCast hc' n
  rw [appellF4Coeff_def]
  linear_combination (norm := ring_nf) ((ascPochhammer ℂ (m + n)).eval a *
    (ascPochhammer ℂ (m + n)).eval b / (m ! * n ! : ℂ)) *
      ((Gamma c' * (Gamma (c' + n))⁻¹) * h + ((ascPochhammer ℂ m).eval c)⁻¹ * h')

/-! ### Exchanging the variables -/

/-- Exchanging the variables of `𝐅₁`: `c_{m,n}(α; β, β′; γ) = c_{n,m}(α; β′, β; γ)`. -/
theorem appellF1Coeff_swap (a b b' c : ℂ) (m n : ℕ) :
    appellF1Coeff a b b' c m n = appellF1Coeff a b' b c n m := by
  rw [appellF1Coeff_def, appellF1Coeff_def, add_comm n m]
  ring

/-- Exchanging the variables of `𝐅₂`: `c_{m,n}(α; β, β′; γ, γ′) = c_{n,m}(α; β′, β; γ′, γ)`. -/
theorem appellF2Coeff_swap (a b b' c c' : ℂ) (m n : ℕ) :
    appellF2Coeff a b b' c c' m n = appellF2Coeff a b' b c' c n m := by
  rw [appellF2Coeff_def, appellF2Coeff_def, add_comm n m]
  ring

/-- Exchanging the variables of `𝐅₃`: `c_{m,n}(α, α′; β, β′; γ) = c_{n,m}(α′, α; β′, β; γ)`. -/
theorem appellF3Coeff_swap (a a' b b' c : ℂ) (m n : ℕ) :
    appellF3Coeff a a' b b' c m n = appellF3Coeff a' a b' b c n m := by
  rw [appellF3Coeff_def, appellF3Coeff_def, add_comm n m]
  ring

/-- Exchanging the variables of `𝐅₄`: `c_{m,n}(α, β; γ, γ′) = c_{n,m}(α, β; γ′, γ)`. -/
theorem appellF4Coeff_swap (a b c c' : ℂ) (m n : ℕ) :
    appellF4Coeff a b c c' m n = appellF4Coeff a b c' c n m := by
  rw [appellF4Coeff_def, appellF4Coeff_def, add_comm n m]
  ring

/-! ### The recurrences -/

/-- `Γ(γ + k)⁻¹ = (γ + k) Γ(γ + k + 1)⁻¹` for every `γ`, written for the index `k + 1`. -/
private theorem inv_Gamma_add_natCast (c : ℂ) (k : ℕ) :
    (Gamma (c + k))⁻¹ = (c + k) * (Gamma (c + (k + 1 : ℕ)))⁻¹ := by
  rw [one_div_Gamma_eq_self_mul_one_div_Gamma_add_one, Nat.cast_succ, add_assoc]

/-- The recurrence of the coefficients of `𝐅₁` in `m`, for all parameters:
`(m + 1)(γ + m + n) c_{m+1,n} = (α + m + n)(β + m) c_{m,n}`. -/
theorem appellF1Coeff_recurrence_left (a b b' c : ℂ) (m n : ℕ) :
    (m + 1) * (c + m + n) * appellF1Coeff a b b' c (m + 1) n =
      (a + m + n) * (b + m) * appellF1Coeff a b b' c m n := by
  rw [appellF1Coeff_def, appellF1Coeff_def, inv_Gamma_add_natCast c (m + n),
    show m + 1 + n = m + n + 1 by omega, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
    Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- The recurrence of the coefficients of `𝐅₁` in `n`, for all parameters:
`(n + 1)(γ + m + n) c_{m,n+1} = (α + m + n)(β′ + n) c_{m,n}`. -/
theorem appellF1Coeff_recurrence_right (a b b' c : ℂ) (m n : ℕ) :
    (n + 1) * (c + m + n) * appellF1Coeff a b b' c m (n + 1) =
      (a + m + n) * (b' + n) * appellF1Coeff a b b' c m n := by
  have h := appellF1Coeff_recurrence_left a b' b c n m
  rw [appellF1Coeff_swap a b' b c (n + 1) m, appellF1Coeff_swap a b' b c n m] at h
  linear_combination h

/-- The recurrence of the coefficients of `𝐅₂` in `m`, for all parameters:
`(m + 1)(γ + m) c_{m+1,n} = (α + m + n)(β + m) c_{m,n}`. -/
theorem appellF2Coeff_recurrence_left (a b b' c c' : ℂ) (m n : ℕ) :
    (m + 1) * (c + m) * appellF2Coeff a b b' c c' (m + 1) n =
      (a + m + n) * (b + m) * appellF2Coeff a b b' c c' m n := by
  rw [appellF2Coeff_def, appellF2Coeff_def, inv_Gamma_add_natCast c m,
    show m + 1 + n = m + n + 1 by omega, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
    Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- The recurrence of the coefficients of `𝐅₂` in `n`, for all parameters:
`(n + 1)(γ′ + n) c_{m,n+1} = (α + m + n)(β′ + n) c_{m,n}`. -/
theorem appellF2Coeff_recurrence_right (a b b' c c' : ℂ) (m n : ℕ) :
    (n + 1) * (c' + n) * appellF2Coeff a b b' c c' m (n + 1) =
      (a + m + n) * (b' + n) * appellF2Coeff a b b' c c' m n := by
  have h := appellF2Coeff_recurrence_left a b' b c' c n m
  rw [appellF2Coeff_swap a b' b c' c (n + 1) m, appellF2Coeff_swap a b' b c' c n m] at h
  linear_combination h

/-- The recurrence of the coefficients of `𝐅₃` in `m`, for all parameters:
`(m + 1)(γ + m + n) c_{m+1,n} = (α + m)(β + m) c_{m,n}`. -/
theorem appellF3Coeff_recurrence_left (a a' b b' c : ℂ) (m n : ℕ) :
    (m + 1) * (c + m + n) * appellF3Coeff a a' b b' c (m + 1) n =
      (a + m) * (b + m) * appellF3Coeff a a' b b' c m n := by
  rw [appellF3Coeff_def, appellF3Coeff_def, inv_Gamma_add_natCast c (m + n),
    show m + 1 + n = m + n + 1 by omega, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
    Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- The recurrence of the coefficients of `𝐅₃` in `n`, for all parameters:
`(n + 1)(γ + m + n) c_{m,n+1} = (α′ + n)(β′ + n) c_{m,n}`. -/
theorem appellF3Coeff_recurrence_right (a a' b b' c : ℂ) (m n : ℕ) :
    (n + 1) * (c + m + n) * appellF3Coeff a a' b b' c m (n + 1) =
      (a' + n) * (b' + n) * appellF3Coeff a a' b b' c m n := by
  have h := appellF3Coeff_recurrence_left a' a b' b c n m
  rw [appellF3Coeff_swap a' a b' b c (n + 1) m, appellF3Coeff_swap a' a b' b c n m] at h
  linear_combination h

/-- The recurrence of the coefficients of `𝐅₄` in `m`, for all parameters:
`(m + 1)(γ + m) c_{m+1,n} = (α + m + n)(β + m + n) c_{m,n}`. -/
theorem appellF4Coeff_recurrence_left (a b c c' : ℂ) (m n : ℕ) :
    (m + 1) * (c + m) * appellF4Coeff a b c c' (m + 1) n =
      (a + m + n) * (b + m + n) * appellF4Coeff a b c c' m n := by
  rw [appellF4Coeff_def, appellF4Coeff_def, inv_Gamma_add_natCast c m,
    show m + 1 + n = m + n + 1 by omega, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
    Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- The recurrence of the coefficients of `𝐅₄` in `n`, for all parameters:
`(n + 1)(γ′ + n) c_{m,n+1} = (α + m + n)(β + m + n) c_{m,n}`. -/
theorem appellF4Coeff_recurrence_right (a b c c' : ℂ) (m n : ℕ) :
    (n + 1) * (c' + n) * appellF4Coeff a b c c' m (n + 1) =
      (a + m + n) * (b + m + n) * appellF4Coeff a b c c' m n := by
  have h := appellF4Coeff_recurrence_left a b c' c n m
  rw [appellF4Coeff_swap a b c' c (n + 1) m, appellF4Coeff_swap a b c' c n m] at h
  linear_combination h

end Complex
