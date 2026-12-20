/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import Mathlib.Data.Nat.Choose.Cast
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# The coefficients of the Appell series

Where they converge, and when their lower parameters are off the poles of `Γ`, the four Appell
functions have the double series expansions `∑_{m,n} c_{m,n} xᵐ yⁿ` (DLMF 16.13.1–16.13.4) with
the classical coefficients

* `F₁(α; β, β′; γ; x, y)`: `(α)_{m+n} (β)ₘ (β′)ₙ / ((γ)_{m+n} m! n!)`,
* `F₂(α; β, β′; γ, γ′; x, y)`: `(α)_{m+n} (β)ₘ (β′)ₙ / ((γ)ₘ (γ′)ₙ m! n!)`,
* `F₃(α, α′; β, β′; γ; x, y)`: `(α)ₘ (α′)ₙ (β)ₘ (β′)ₙ / ((γ)_{m+n} m! n!)`,
* `F₄(α, β; γ, γ′; x, y)`: `(α)_{m+n} (β)_{m+n} / ((γ)ₘ (γ′)ₙ m! n!)`.

This file defines the coefficients of the regularized series `𝐅₁ = F₁/Γ(γ)`,
`𝐅₂ = F₂/(Γ(γ) Γ(γ′))`, `𝐅₃ = F₃/Γ(γ)` and `𝐅₄ = F₄/(Γ(γ) Γ(γ′))`, in which every reciprocal
Pochhammer symbol `1/(γ)ₖ` of a bottom parameter is replaced by `Γ(γ + k)⁻¹`. These
reciprocal-Gamma formulas are defined for all complex parameters, the bottom ones included at the
poles of `Γ`; the quotient descriptions `F₁/Γ(γ)`, … are identities of coefficients, and they hold
only off the poles of the bottom parameters. The file is about the coefficients alone: it defines
neither the sums of the double series nor their analytic continuations.

## Main definitions

* `Complex.appellF1Coeff`, `Complex.appellF2Coeff`, `Complex.appellF3Coeff`,
  `Complex.appellF4Coeff`: the coefficients of `xᵐ yⁿ` in `𝐅₁`, `𝐅₂`, `𝐅₃`, `𝐅₄`.

## Main results

* `Complex.appellF1Coeff_zero_zero` and its analogues: the constant terms `Γ(γ)⁻¹` and
  `Γ(γ)⁻¹ Γ(γ′)⁻¹`.
* `Complex.appellF2Coeff_one`: at `α = β = β′ = γ = γ′ = 1` the coefficients of `𝐅₂` are the
  binomial coefficients `(m+n choose m)`.
* `Complex.appellF1Coeff_zero_right`, `Complex.appellF1Coeff_zero_left` and their analogues: on
  the two axes the coefficients are those of a regularized Gauss series,
  `Complex.regularizedHGFunCoeff` with two upper and one lower parameter (times the reciprocal
  Gamma factor of the unused lower parameter for `𝐅₂` and `𝐅₄`). They are `simp` lemmas of low
  priority, so that the constant terms take precedence.
* `Complex.appellF1Coeff_eq_mul_coeff_regularizedGaussHGFunSeries` and its analogues: for fixed
  `n`, the coefficients in `m` are a factor depending on `n` times the coefficients of a
  regularized Gauss series with shifted parameters.
* `Complex.gamma_mul_appellF1Coeff` and its analogues: when no bottom parameter lies in
  `{0, −1, −2, …}`, the Gamma factors times the regularized coefficient are the classical
  coefficient.
* `Complex.appellF1Coeff_recurrence_left`, `Complex.appellF1Coeff_recurrence_right` and their
  analogues: the recurrences of the coefficients in `m` and in `n`, in cross-multiplied form,
  for all parameters, for example `(m + 1)(γ + m + n) c_{m+1,n} = (α + m + n)(β + m) c_{m,n}`
  for `𝐅₁`. Wherever the current coefficient and the corresponding recurrence prefactor (here
  `(m + 1)(γ + m + n)`) are nonzero, the ratios `c_{m+1,n}/c_{m,n}` and `c_{m,n+1}/c_{m,n}` are
  rational in `m` and `n`, which is Horn's definition of a hypergeometric series in two
  variables.
* `Complex.appellF1Coeff_recurrence_mixed`: the recurrence
  `(n + 1)(β + m) c_{m,n+1} = (m + 1)(β′ + n) c_{m+1,n}` between neighbouring coefficients of `𝐅₁`.
* `Complex.add_one_mul_appellF1Coeff_add_one_left` and its analogues: the coefficient form of
  the derivative in `x`, for example `(m + 1) c_{m+1,n}(α; β, β′; γ) = α β c_{m,n}(α + 1; β + 1,
  β′; γ + 1)` for `𝐅₁`, and `Complex.add_one_mul_appellF1Coeff_add_one_right`: the derivative in
  `y` for `𝐅₁`.
* `Complex.appellF1Coeff_swap` and its analogues: exchanging the two variables.
* `Complex.appellF3Coeff_comm_left`, `Complex.appellF3Coeff_comm_right`,
  `Complex.appellF4Coeff_comm`: the symmetries of the coefficients of `𝐅₃` in `α ↔ β` and in
  `α′ ↔ β′`, and of those of `𝐅₄` in `α ↔ β`.
* `Complex.appellF1Coeff_conj` and its analogues: conjugating the parameters.
* `Complex.appellF1Coeff_param_zero_of_ne_zero`, `Complex.appellF3Coeff_param_zero_of_ne_zero`:
  for `β′ = 0` the coefficients of `𝐅₁` and `𝐅₃` with `n ≠ 0` vanish.

## Implementation notes

The recurrences in `m` are those of the regularized Gauss coefficients,
`Complex.add_one_mul_mul_coeff_regularizedGaussHGFunSeries_add_one` (the Gauss case of
`Complex.add_one_mul_prod_map_add_mul_regularizedHGFunCoeff_add_one`), through the fixed-`n`
expansions; they hold at the poles too, because `Γ(s)⁻¹ = s Γ(s + 1)⁻¹` for every `s`.
The recurrences in `m` follow the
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

open Polynomial ComplexConjugate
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

/-! ### Symmetries in the parameters and conjugation -/

/-- The coefficients of `𝐅₁` at conjugate parameters are the conjugates. -/
theorem appellF1Coeff_conj (a b b' c : ℂ) (m n : ℕ) :
    appellF1Coeff (conj a) (conj b) (conj b') (conj c) m n = conj (appellF1Coeff a b b' c m n) := by
  simp only [appellF1Coeff_def, map_div₀, map_mul, map_inv₀, map_natCast, ← Gamma_conj, map_add,
    ← eval₂_at_apply, ← ascPochhammer_eval₂]

/-- The coefficients of `𝐅₂` at conjugate parameters are the conjugates. -/
theorem appellF2Coeff_conj (a b b' c c' : ℂ) (m n : ℕ) :
    appellF2Coeff (conj a) (conj b) (conj b') (conj c) (conj c') m n =
      conj (appellF2Coeff a b b' c c' m n) := by
  simp only [appellF2Coeff_def, map_div₀, map_mul, map_inv₀, map_natCast, ← Gamma_conj, map_add,
    ← eval₂_at_apply, ← ascPochhammer_eval₂]

/-- The coefficients of `𝐅₃` at conjugate parameters are the conjugates. -/
theorem appellF3Coeff_conj (a a' b b' c : ℂ) (m n : ℕ) :
    appellF3Coeff (conj a) (conj a') (conj b) (conj b') (conj c) m n =
      conj (appellF3Coeff a a' b b' c m n) := by
  simp only [appellF3Coeff_def, map_div₀, map_mul, map_inv₀, map_natCast, ← Gamma_conj, map_add,
    ← eval₂_at_apply, ← ascPochhammer_eval₂]

/-- The coefficients of `𝐅₄` at conjugate parameters are the conjugates. -/
theorem appellF4Coeff_conj (a b c c' : ℂ) (m n : ℕ) :
    appellF4Coeff (conj a) (conj b) (conj c) (conj c') m n =
      conj (appellF4Coeff a b c c' m n) := by
  simp only [appellF4Coeff_def, map_div₀, map_mul, map_inv₀, map_natCast, ← Gamma_conj, map_add,
    ← eval₂_at_apply, ← ascPochhammer_eval₂]

/-- The coefficients of `𝐅₃` are symmetric in `α` and `β`. -/
theorem appellF3Coeff_comm_left (a a' b b' c : ℂ) (m n : ℕ) :
    appellF3Coeff a a' b b' c m n = appellF3Coeff b a' a b' c m n := by
  rw [appellF3Coeff_def, appellF3Coeff_def]
  ring

/-- The coefficients of `𝐅₃` are symmetric in `α′` and `β′`. -/
theorem appellF3Coeff_comm_right (a a' b b' c : ℂ) (m n : ℕ) :
    appellF3Coeff a a' b b' c m n = appellF3Coeff a b' b a' c m n := by
  rw [appellF3Coeff_def, appellF3Coeff_def]
  ring

/-- The coefficients of `𝐅₄` are symmetric in `α` and `β`. -/
theorem appellF4Coeff_comm (a b c c' : ℂ) (m n : ℕ) :
    appellF4Coeff a b c c' m n = appellF4Coeff b a c c' m n := by
  rw [appellF4Coeff_def, appellF4Coeff_def]
  ring

/-! ### Constant terms, axes and fixed-index expansions -/

/-- The constant term of `𝐅₁` is `Γ(γ)⁻¹`. -/
@[simp]
theorem appellF1Coeff_zero_zero (a b b' c : ℂ) : appellF1Coeff a b b' c 0 0 = (Gamma c)⁻¹ := by
  simp [appellF1Coeff_def]

/-- The constant term of `𝐅₂` is `Γ(γ)⁻¹ Γ(γ′)⁻¹`. -/
@[simp]
theorem appellF2Coeff_zero_zero (a b b' c c' : ℂ) :
    appellF2Coeff a b b' c c' 0 0 = (Gamma c)⁻¹ * (Gamma c')⁻¹ := by
  simp [appellF2Coeff_def]

/-- The constant term of `𝐅₃` is `Γ(γ)⁻¹`. -/
@[simp]
theorem appellF3Coeff_zero_zero (a a' b b' c : ℂ) :
    appellF3Coeff a a' b b' c 0 0 = (Gamma c)⁻¹ := by
  simp [appellF3Coeff_def]

/-- The constant term of `𝐅₄` is `Γ(γ)⁻¹ Γ(γ′)⁻¹`. -/
@[simp]
theorem appellF4Coeff_zero_zero (a b c c' : ℂ) :
    appellF4Coeff a b c c' 0 0 = (Gamma c)⁻¹ * (Gamma c')⁻¹ := by
  simp [appellF4Coeff_def]

/-- At `α = β = β′ = γ = γ′ = 1` the coefficient of `𝐅₂` is the binomial coefficient
`(m+n choose m)`. -/
@[simp]
theorem appellF2Coeff_one (m n : ℕ) : appellF2Coeff 1 1 1 1 1 m n = (m + n).choose m := by
  simp only [appellF2Coeff_def, ascPochhammer_eval_one, add_comm (1 : ℂ) (m : ℂ),
    add_comm (1 : ℂ) (n : ℂ), Gamma_nat_eq_factorial]
  rw [Nat.cast_add_choose]
  have hm : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
  have hn : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  field_simp

/-- For fixed `n`, the coefficients of `𝐅₁` in `m` are `(α)ₙ (β′)ₙ / n!` times those of the
regularized Gauss series `𝐅(α + n, β; γ + n; ·)`. -/
theorem appellF1Coeff_eq_mul_coeff_regularizedGaussHGFunSeries (a b b' c : ℂ) (m n : ℕ) :
    appellF1Coeff a b b' c m n = (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b' /
      (n ! : ℂ) * (regularizedGaussHGFunSeries (a + n) b (c + n)).coeff m := by
  have hΓ : Gamma (c + (m + n : ℕ)) = Gamma (c + n + m) := by
    rw [Nat.cast_add, add_comm (m : ℂ), add_assoc]
  rw [appellF1Coeff_def, coeff_regularizedGaussHGFunSeries, hΓ, add_comm m n,
    TauCeti.ascPochhammer_add_eval]
  ring

/-- For fixed `n`, the coefficients of `𝐅₂` in `m` are `(α)ₙ (β′)ₙ Γ(γ′ + n)⁻¹ / n!` times those
of the regularized Gauss series `𝐅(α + n, β; γ; ·)`. -/
theorem appellF2Coeff_eq_mul_coeff_regularizedGaussHGFunSeries (a b b' c c' : ℂ) (m n : ℕ) :
    appellF2Coeff a b b' c c' m n = (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b' *
      (Gamma (c' + n))⁻¹ / (n ! : ℂ) * (regularizedGaussHGFunSeries (a + n) b c).coeff m := by
  rw [appellF2Coeff_def, coeff_regularizedGaussHGFunSeries, add_comm m n,
    TauCeti.ascPochhammer_add_eval]
  ring

/-- For fixed `n`, the coefficients of `𝐅₃` in `m` are `(α′)ₙ (β′)ₙ / n!` times those of the
regularized Gauss series `𝐅(α, β; γ + n; ·)`. -/
theorem appellF3Coeff_eq_mul_coeff_regularizedGaussHGFunSeries (a a' b b' c : ℂ) (m n : ℕ) :
    appellF3Coeff a a' b b' c m n = (ascPochhammer ℂ n).eval a' * (ascPochhammer ℂ n).eval b' /
      (n ! : ℂ) * (regularizedGaussHGFunSeries a b (c + n)).coeff m := by
  have hΓ : Gamma (c + (m + n : ℕ)) = Gamma (c + n + m) := by
    rw [Nat.cast_add, add_comm (m : ℂ), add_assoc]
  rw [appellF3Coeff_def, coeff_regularizedGaussHGFunSeries, hΓ]
  ring

/-- For fixed `n`, the coefficients of `𝐅₄` in `m` are `(α)ₙ (β)ₙ Γ(γ′ + n)⁻¹ / n!` times those
of the regularized Gauss series `𝐅(α + n, β + n; γ; ·)`. -/
theorem appellF4Coeff_eq_mul_coeff_regularizedGaussHGFunSeries (a b c c' : ℂ) (m n : ℕ) :
    appellF4Coeff a b c c' m n = (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b *
      (Gamma (c' + n))⁻¹ / (n ! : ℂ) *
        (regularizedGaussHGFunSeries (a + n) (b + n) c).coeff m := by
  rw [appellF4Coeff_def, coeff_regularizedGaussHGFunSeries, add_comm m n,
    TauCeti.ascPochhammer_add_eval, TauCeti.ascPochhammer_add_eval]
  ring

/-- On the axis `n = 0`, the coefficients of `𝐅₁` are those of `𝐅(α, β; γ; ·)`. -/
@[simp low]
theorem appellF1Coeff_zero_right (a b b' c : ℂ) (m : ℕ) :
    appellF1Coeff a b b' c m 0 = regularizedHGFunCoeff {a, b} {c} m := by
  rw [← congrFun regularizedHGFunSeries_coeff m, ← regularizedGaussHGFunSeries]
  simp [appellF1Coeff_eq_mul_coeff_regularizedGaussHGFunSeries]

/-- On the axis `m = 0`, the coefficients of `𝐅₁` are those of `𝐅(α, β′; γ; ·)`. -/
@[simp low]
theorem appellF1Coeff_zero_left (a b b' c : ℂ) (n : ℕ) :
    appellF1Coeff a b b' c 0 n = regularizedHGFunCoeff {a, b'} {c} n := by
  rw [appellF1Coeff_swap, appellF1Coeff_zero_right]

/-- On the axis `n = 0`, the coefficients of `𝐅₂` are `Γ(γ′)⁻¹` times those of `𝐅(α, β; γ; ·)`. -/
@[simp low]
theorem appellF2Coeff_zero_right (a b b' c c' : ℂ) (m : ℕ) :
    appellF2Coeff a b b' c c' m 0 = regularizedHGFunCoeff {a, b} {c} m * (Gamma c')⁻¹ := by
  rw [← congrFun regularizedHGFunSeries_coeff m, ← regularizedGaussHGFunSeries]
  simp [appellF2Coeff_eq_mul_coeff_regularizedGaussHGFunSeries, mul_comm]

/-- On the axis `m = 0`, the coefficients of `𝐅₂` are `Γ(γ)⁻¹` times those of `𝐅(α, β′; γ′; ·)`.
-/
@[simp low]
theorem appellF2Coeff_zero_left (a b b' c c' : ℂ) (n : ℕ) :
    appellF2Coeff a b b' c c' 0 n = regularizedHGFunCoeff {a, b'} {c'} n * (Gamma c)⁻¹ := by
  rw [appellF2Coeff_swap, appellF2Coeff_zero_right]

/-- On the axis `n = 0`, the coefficients of `𝐅₃` are those of `𝐅(α, β; γ; ·)`. -/
@[simp low]
theorem appellF3Coeff_zero_right (a a' b b' c : ℂ) (m : ℕ) :
    appellF3Coeff a a' b b' c m 0 = regularizedHGFunCoeff {a, b} {c} m := by
  rw [← congrFun regularizedHGFunSeries_coeff m, ← regularizedGaussHGFunSeries]
  simp [appellF3Coeff_eq_mul_coeff_regularizedGaussHGFunSeries]

/-- On the axis `m = 0`, the coefficients of `𝐅₃` are those of `𝐅(α′, β′; γ; ·)`. -/
@[simp low]
theorem appellF3Coeff_zero_left (a a' b b' c : ℂ) (n : ℕ) :
    appellF3Coeff a a' b b' c 0 n = regularizedHGFunCoeff {a', b'} {c} n := by
  rw [appellF3Coeff_swap, appellF3Coeff_zero_right]

/-- On the axis `n = 0`, the coefficients of `𝐅₄` are `Γ(γ′)⁻¹` times those of `𝐅(α, β; γ; ·)`. -/
@[simp low]
theorem appellF4Coeff_zero_right (a b c c' : ℂ) (m : ℕ) :
    appellF4Coeff a b c c' m 0 = regularizedHGFunCoeff {a, b} {c} m * (Gamma c')⁻¹ := by
  rw [← congrFun regularizedHGFunSeries_coeff m, ← regularizedGaussHGFunSeries]
  simp [appellF4Coeff_eq_mul_coeff_regularizedGaussHGFunSeries, mul_comm]

/-- On the axis `m = 0`, the coefficients of `𝐅₄` are `Γ(γ)⁻¹` times those of `𝐅(α, β; γ′; ·)`. -/
@[simp low]
theorem appellF4Coeff_zero_left (a b c c' : ℂ) (n : ℕ) :
    appellF4Coeff a b c c' 0 n = regularizedHGFunCoeff {a, b} {c'} n * (Gamma c)⁻¹ := by
  rw [appellF4Coeff_swap, appellF4Coeff_zero_right]

/-- For `β′ = 0` the coefficients of `𝐅₁` with `n ≠ 0` vanish, since `(0)ₙ = 0`. -/
@[simp]
theorem appellF1Coeff_param_zero_of_ne_zero (a b c : ℂ) (m : ℕ) {n : ℕ} (hn : n ≠ 0) :
    appellF1Coeff a b 0 c m n = 0 := by
  rw [appellF1Coeff_def, ascPochhammer_ne_zero_eval_zero ℂ hn, mul_zero, zero_mul, zero_div]

/-- For `β′ = 0` the coefficients of `𝐅₃` with `n ≠ 0` vanish, since `(0)ₙ = 0`. -/
@[simp]
theorem appellF3Coeff_param_zero_of_ne_zero (a a' b c : ℂ) (m : ℕ) {n : ℕ} (hn : n ≠ 0) :
    appellF3Coeff a a' b 0 c m n = 0 := by
  rw [appellF3Coeff_def, ascPochhammer_ne_zero_eval_zero ℂ hn, mul_zero, zero_mul, zero_div]

/-! ### The classical coefficients -/

/-- The classical coefficient of `F₁` (DLMF 16.13.1): for `γ ∉ {0, −1, −2, …}`,
`Γ(γ)` times the coefficient of `𝐅₁` is `(α)_{m+n} (β)ₘ (β′)ₙ / ((γ)_{m+n} m! n!)`. -/
theorem gamma_mul_appellF1Coeff (a b b' : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c ≠ -k) (m n : ℕ) :
    Gamma c * appellF1Coeff a b b' c m n =
      (ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b *
        (ascPochhammer ℂ n).eval b' / ((ascPochhammer ℂ (m + n)).eval c * m ! * n !) := by
  -- `Γ(γ) Γ(γ + m + n)⁻¹ = 1/(γ)_{m+n}`
  have h := congrArg (·⁻¹) (Gamma_add_nat_div_Gamma_eq (n := m + n) c hc)
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv] at h
  rw [appellF1Coeff_def]
  linear_combination ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b *
    (ascPochhammer ℂ n).eval b' / (m ! * n ! : ℂ)) * h

/-- The classical coefficient of `F₂` (DLMF 16.13.2): for `γ, γ′ ∉ {0, −1, −2, …}`,
`Γ(γ) Γ(γ′)` times the coefficient of `𝐅₂` is `(α)_{m+n} (β)ₘ (β′)ₙ / ((γ)ₘ (γ′)ₙ m! n!)`. -/
theorem gamma_mul_gamma_mul_appellF2Coeff (a b b' : ℂ) {c c' : ℂ} (hc : ∀ k : ℕ, c ≠ -k)
    (hc' : ∀ k : ℕ, c' ≠ -k) (m n : ℕ) :
    Gamma c * Gamma c' * appellF2Coeff a b b' c c' m n =
      (ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b *
        (ascPochhammer ℂ n).eval b' /
          ((ascPochhammer ℂ m).eval c * (ascPochhammer ℂ n).eval c' * m ! * n !) := by
  -- `Γ(γ) Γ(γ + m)⁻¹ Γ(γ′) Γ(γ′ + n)⁻¹ = 1/((γ)ₘ (γ′)ₙ)`
  have h := congrArg₂ (·⁻¹ * ·⁻¹) (Gamma_add_nat_div_Gamma_eq (n := m) c hc)
    (Gamma_add_nat_div_Gamma_eq (n := n) c' hc')
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv] at h
  rw [appellF2Coeff_def]
  linear_combination ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b *
    (ascPochhammer ℂ n).eval b' / (m ! * n ! : ℂ)) * h

/-- The classical coefficient of `F₃` (DLMF 16.13.3): for `γ ∉ {0, −1, −2, …}`,
`Γ(γ)` times the coefficient of `𝐅₃` is `(α)ₘ (α′)ₙ (β)ₘ (β′)ₙ / ((γ)_{m+n} m! n!)`. -/
theorem gamma_mul_appellF3Coeff (a a' b b' : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c ≠ -k) (m n : ℕ) :
    Gamma c * appellF3Coeff a a' b b' c m n =
      (ascPochhammer ℂ m).eval a * (ascPochhammer ℂ n).eval a' * (ascPochhammer ℂ m).eval b *
        (ascPochhammer ℂ n).eval b' / ((ascPochhammer ℂ (m + n)).eval c * m ! * n !) := by
  -- `Γ(γ) Γ(γ + m + n)⁻¹ = 1/(γ)_{m+n}`
  have h := congrArg (·⁻¹) (Gamma_add_nat_div_Gamma_eq (n := m + n) c hc)
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv] at h
  rw [appellF3Coeff_def]
  linear_combination ((ascPochhammer ℂ m).eval a * (ascPochhammer ℂ n).eval a' *
    (ascPochhammer ℂ m).eval b * (ascPochhammer ℂ n).eval b' / (m ! * n ! : ℂ)) * h

/-- The classical coefficient of `F₄` (DLMF 16.13.4): for `γ, γ′ ∉ {0, −1, −2, …}`,
`Γ(γ) Γ(γ′)` times the coefficient of `𝐅₄` is `(α)_{m+n} (β)_{m+n} / ((γ)ₘ (γ′)ₙ m! n!)`. -/
theorem gamma_mul_gamma_mul_appellF4Coeff (a b : ℂ) {c c' : ℂ} (hc : ∀ k : ℕ, c ≠ -k)
    (hc' : ∀ k : ℕ, c' ≠ -k) (m n : ℕ) :
    Gamma c * Gamma c' * appellF4Coeff a b c c' m n =
      (ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ (m + n)).eval b /
        ((ascPochhammer ℂ m).eval c * (ascPochhammer ℂ n).eval c' * m ! * n !) := by
  -- `Γ(γ) Γ(γ + m)⁻¹ Γ(γ′) Γ(γ′ + n)⁻¹ = 1/((γ)ₘ (γ′)ₙ)`
  have h := congrArg₂ (·⁻¹ * ·⁻¹) (Gamma_add_nat_div_Gamma_eq (n := m) c hc)
    (Gamma_add_nat_div_Gamma_eq (n := n) c' hc')
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv] at h
  rw [appellF4Coeff_def]
  linear_combination ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ (m + n)).eval b /
    (m ! * n ! : ℂ)) * h

/-! ### The recurrences -/

/-- The recurrence of the coefficients of `𝐅₁` in `m`, for all parameters:
`(m + 1)(γ + m + n) c_{m+1,n} = (α + m + n)(β + m) c_{m,n}`. -/
theorem appellF1Coeff_recurrence_left (a b b' c : ℂ) (m n : ℕ) :
    (m + 1) * (c + m + n) * appellF1Coeff a b b' c (m + 1) n =
      (a + m + n) * (b + m) * appellF1Coeff a b b' c m n := by
  rw [appellF1Coeff_eq_mul_coeff_regularizedGaussHGFunSeries,
    appellF1Coeff_eq_mul_coeff_regularizedGaussHGFunSeries]
  linear_combination (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b' / (n ! : ℂ) *
    add_one_mul_mul_coeff_regularizedGaussHGFunSeries_add_one (a + n) b (c + n) m

/-- The recurrence of the coefficients of `𝐅₁` in `n`, for all parameters:
`(n + 1)(γ + m + n) c_{m,n+1} = (α + m + n)(β′ + n) c_{m,n}`. -/
theorem appellF1Coeff_recurrence_right (a b b' c : ℂ) (m n : ℕ) :
    (n + 1) * (c + m + n) * appellF1Coeff a b b' c m (n + 1) =
      (a + m + n) * (b' + n) * appellF1Coeff a b b' c m n := by
  have h := appellF1Coeff_recurrence_left a b' b c n m
  rw [appellF1Coeff_swap a b' b c (n + 1) m, appellF1Coeff_swap a b' b c n m] at h
  linear_combination h

/-- The mixed recurrence of the coefficients of `𝐅₁`, for all parameters:
`(n + 1)(β + m) c_{m,n+1} = (m + 1)(β′ + n) c_{m+1,n}`. Multiplied by `γ + m + n` it follows from
the recurrences in `m` and in `n`; it holds also when that factor vanishes. -/
theorem appellF1Coeff_recurrence_mixed (a b b' c : ℂ) (m n : ℕ) :
    (n + 1) * (b + m) * appellF1Coeff a b b' c m (n + 1) =
      (m + 1) * (b' + n) * appellF1Coeff a b b' c (m + 1) n := by
  rw [appellF1Coeff_def, appellF1Coeff_def, ← add_assoc m n 1, Nat.add_right_comm m 1 n,
    ascPochhammer_succ_eval m b, ascPochhammer_succ_eval n b', Nat.factorial_succ,
    Nat.factorial_succ]
  push_cast
  field_simp

/-- The recurrence of the coefficients of `𝐅₂` in `m`, for all parameters:
`(m + 1)(γ + m) c_{m+1,n} = (α + m + n)(β + m) c_{m,n}`. -/
theorem appellF2Coeff_recurrence_left (a b b' c c' : ℂ) (m n : ℕ) :
    (m + 1) * (c + m) * appellF2Coeff a b b' c c' (m + 1) n =
      (a + m + n) * (b + m) * appellF2Coeff a b b' c c' m n := by
  rw [appellF2Coeff_eq_mul_coeff_regularizedGaussHGFunSeries,
    appellF2Coeff_eq_mul_coeff_regularizedGaussHGFunSeries]
  linear_combination (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b' *
    (Gamma (c' + n))⁻¹ / (n ! : ℂ) *
      add_one_mul_mul_coeff_regularizedGaussHGFunSeries_add_one (a + n) b c m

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
  rw [appellF3Coeff_eq_mul_coeff_regularizedGaussHGFunSeries,
    appellF3Coeff_eq_mul_coeff_regularizedGaussHGFunSeries]
  linear_combination (ascPochhammer ℂ n).eval a' * (ascPochhammer ℂ n).eval b' / (n ! : ℂ) *
    add_one_mul_mul_coeff_regularizedGaussHGFunSeries_add_one a b (c + n) m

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
  rw [appellF4Coeff_eq_mul_coeff_regularizedGaussHGFunSeries,
    appellF4Coeff_eq_mul_coeff_regularizedGaussHGFunSeries]
  linear_combination (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b *
    (Gamma (c' + n))⁻¹ / (n ! : ℂ) *
      add_one_mul_mul_coeff_regularizedGaussHGFunSeries_add_one (a + n) (b + n) c m

/-- The recurrence of the coefficients of `𝐅₄` in `n`, for all parameters:
`(n + 1)(γ′ + n) c_{m,n+1} = (α + m + n)(β + m + n) c_{m,n}`. -/
theorem appellF4Coeff_recurrence_right (a b c c' : ℂ) (m n : ℕ) :
    (n + 1) * (c' + n) * appellF4Coeff a b c c' m (n + 1) =
      (a + m + n) * (b + m + n) * appellF4Coeff a b c c' m n := by
  have h := appellF4Coeff_recurrence_left a b c' c n m
  rw [appellF4Coeff_swap a b c' c (n + 1) m, appellF4Coeff_swap a b c' c n m] at h
  linear_combination h

/-! ### Differentiation -/

/-- The coefficients of `∂ₓ 𝐅₁`, for all parameters:
`(m + 1) c_{m+1,n}(α; β, β′; γ) = α β c_{m,n}(α + 1; β + 1, β′; γ + 1)`. -/
theorem add_one_mul_appellF1Coeff_add_one_left (a b b' c : ℂ) (m n : ℕ) :
    (m + 1) * appellF1Coeff a b b' c (m + 1) n =
      a * b * appellF1Coeff (a + 1) (b + 1) b' (c + 1) m n := by
  have hΓ : c + ((m + 1 + n : ℕ) : ℂ) = c + 1 + ((m + n : ℕ) : ℂ) := by push_cast; ring
  rw [appellF1Coeff_def, appellF1Coeff_def, hΓ, Nat.add_right_comm,
    TauCeti.ascPochhammer_succ_eval_left, TauCeti.ascPochhammer_succ_eval_left,
    Nat.factorial_succ]
  push_cast
  field_simp

/-- The coefficients of `∂ᵧ 𝐅₁`, for all parameters:
`(n + 1) c_{m,n+1}(α; β, β′; γ) = α β′ c_{m,n}(α + 1; β, β′ + 1; γ + 1)`. -/
theorem add_one_mul_appellF1Coeff_add_one_right (a b b' c : ℂ) (m n : ℕ) :
    (n + 1) * appellF1Coeff a b b' c m (n + 1) =
      a * b' * appellF1Coeff (a + 1) b (b' + 1) (c + 1) m n := by
  rw [appellF1Coeff_swap, add_one_mul_appellF1Coeff_add_one_left, appellF1Coeff_swap]

/-- The coefficients of `∂ₓ 𝐅₂`, for all parameters:
`(m + 1) c_{m+1,n}(α; β, β′; γ, γ′) = α β c_{m,n}(α + 1; β + 1, β′; γ + 1, γ′)`. -/
theorem add_one_mul_appellF2Coeff_add_one_left (a b b' c c' : ℂ) (m n : ℕ) :
    (m + 1) * appellF2Coeff a b b' c c' (m + 1) n =
      a * b * appellF2Coeff (a + 1) (b + 1) b' (c + 1) c' m n := by
  have hΓ : c + ((m + 1 : ℕ) : ℂ) = c + 1 + (m : ℂ) := by push_cast; ring
  rw [appellF2Coeff_def, appellF2Coeff_def, hΓ, Nat.add_right_comm,
    TauCeti.ascPochhammer_succ_eval_left, TauCeti.ascPochhammer_succ_eval_left,
    Nat.factorial_succ]
  push_cast
  field_simp

/-- The coefficients of `∂ₓ 𝐅₃`, for all parameters:
`(m + 1) c_{m+1,n}(α, α′; β, β′; γ) = α β c_{m,n}(α + 1, α′; β + 1, β′; γ + 1)`. -/
theorem add_one_mul_appellF3Coeff_add_one_left (a a' b b' c : ℂ) (m n : ℕ) :
    (m + 1) * appellF3Coeff a a' b b' c (m + 1) n =
      a * b * appellF3Coeff (a + 1) a' (b + 1) b' (c + 1) m n := by
  have hΓ : c + ((m + 1 + n : ℕ) : ℂ) = c + 1 + ((m + n : ℕ) : ℂ) := by push_cast; ring
  rw [appellF3Coeff_def, appellF3Coeff_def, hΓ, TauCeti.ascPochhammer_succ_eval_left,
    TauCeti.ascPochhammer_succ_eval_left, Nat.factorial_succ]
  push_cast
  field_simp

/-- The coefficients of `∂ₓ 𝐅₄`, for all parameters:
`(m + 1) c_{m+1,n}(α, β; γ, γ′) = α β c_{m,n}(α + 1, β + 1; γ + 1, γ′)`. -/
theorem add_one_mul_appellF4Coeff_add_one_left (a b c c' : ℂ) (m n : ℕ) :
    (m + 1) * appellF4Coeff a b c c' (m + 1) n =
      a * b * appellF4Coeff (a + 1) (b + 1) (c + 1) c' m n := by
  have hΓ : c + ((m + 1 : ℕ) : ℂ) = c + 1 + (m : ℂ) := by push_cast; ring
  rw [appellF4Coeff_def, appellF4Coeff_def, hΓ, Nat.add_right_comm,
    TauCeti.ascPochhammer_succ_eval_left, TauCeti.ascPochhammer_succ_eval_left,
    Nat.factorial_succ]
  push_cast
  field_simp

end Complex
