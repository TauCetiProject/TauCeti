/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import TauCeti.NumberTheory.ArithmeticFunction.CompletelyAdditive

/-!
# Selberg's identity for `μ · log²`

Multiplying an arithmetic function pointwise by `log` is a derivation of the Dirichlet ring,
`(f * g) · log = (f · log) * g + f * (g · log)`, because `log` is completely additive
(`ArithmeticFunction.isCompletelyAdditive_log`). Applied to `μ * ζ = 1` and `Λ = μ * log` it gives
`μ · log = -(μ * Λ)`, and applied once more,

`μ · log² = μ * (Λ * Λ - Λ · log)`.

This is Selberg's identity in the form used by Ramaré to transfer explicit estimates for the
primes to explicit bounds for the Mertens function: summed over `n ≤ D` it writes
`∑_{d ≤ D} μ(d) log² d` through the summatory function of `Λ * Λ - Λ · log`, whose main term is
`-2γ D`.

## Main results

* `ArithmeticFunction.isCompletelyAdditive_log`: `log` is completely additive.
* `ArithmeticFunction.coe_moebius_pmul_log`: `μ · log = -(μ * Λ)`.
* `ArithmeticFunction.coe_moebius_pmul_log_ppow_two`: Selberg's identity
  `μ · log² = μ * (Λ * Λ - Λ · log)`.

## References

* O. Ramaré, *From explicit estimates for the primes to explicit estimates for the Möbius
  function*, Acta Arith. 157 (2013), 365–379, equation (3.3).
-/

public section

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace ArithmeticFunction

/-- The arithmetic function `log` is completely additive. -/
theorem isCompletelyAdditive_log : IsCompletelyAdditive log where
  map_one := by simp [log_apply]
  map_mul hm hn := by
    simp only [log_apply, Nat.cast_mul]
    exact Real.log_mul (Nat.cast_ne_zero.mpr hm) (Nat.cast_ne_zero.mpr hn)

/-- `μ · log = -(μ * Λ)`: the pointwise product of the Möbius function with `log` is minus the
Dirichlet convolution of `μ` with the von Mangoldt function. -/
theorem coe_moebius_pmul_log : (μ : ArithmeticFunction ℝ).pmul log = -(μ * Λ) := by
  have hzeta : (μ : ArithmeticFunction ℝ).pmul log * ζ = -Λ := by
    ext n
    rw [coe_mul_zeta_apply]
    simp_rw [pmul_apply, intCoe_apply]
    exact sum_moebius_mul_log_eq
  rw [← mul_neg, ← hzeta, mul_comm, mul_assoc, coe_zeta_mul_coe_moebius, mul_one]

/-- **Selberg's identity** `μ · log² = μ * (Λ * Λ - Λ · log)`: at every `n`,
`μ(n) log² n = ∑_{d ∣ n} μ(d) ((Λ * Λ)(n / d) - Λ(n / d) log (n / d))`. -/
theorem coe_moebius_pmul_log_ppow_two :
    (μ : ArithmeticFunction ℝ).pmul (log.ppow 2) = μ * (Λ * Λ - pmul Λ log) := by
  have h : (μ : ArithmeticFunction ℝ).pmul (log.ppow 2) =
      ((μ : ArithmeticFunction ℝ).pmul log).pmul log := by
    ext n
    simp only [pmul_apply, ppow_apply two_pos]
    ring
  have hneg : (-(μ * Λ : ArithmeticFunction ℝ)).pmul log =
      -((μ * Λ : ArithmeticFunction ℝ).pmul log) := by
    ext n
    simp only [pmul_apply, neg_apply, neg_mul]
  rw [h, coe_moebius_pmul_log, hneg, isCompletelyAdditive_log.mul_pmul, coe_moebius_pmul_log]
  ring

end ArithmeticFunction
