/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import TauCeti.Combinatorics.Enumerative.Pentagonal.EulerFunction
public import TauCeti.NumberTheory.ModularForms.DedekindEta.Quotient
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic

/-!
# Eta quotients of prime level as Euler products

Let `p` be a prime and let `a`, `b` be natural numbers with `a + p b = 24 m`. The eta quotient
`f(τ) = η(τ)^a η(pτ)^b` is `q^m E(q)^a E(q^p)^b` in `q = e^{2π i τ}`, where
`E(q) = ∏ₙ (1 - qⁿ)` is the Euler function. So near `q = 0` the cusp function of `f` is
`q ↦ q^m E(q)^a E(q^p)^b`, and the `q`-expansion of `f` is `X^m P(X)^a P(X^p)^b`, where the
pentagonal series `P` is the Taylor series of `E`. Examples are the eta products
`η(τ)^r η(pτ)^r` with `r (p + 1) = 24`, such as `η(τ)² η(11τ)²` and `η(τ) η(23τ)`.

## Main results

* `TauCeti.ModularForm.etaQuotient_prime_eq_eulerFunction`: `f = q^m E(q)^a E(q^p)^b`.
* `TauCeti.ModularForm.cuspFunction_etaQuotient_prime_eventuallyEq`: near `0` the cusp function
  of `f` is `q ↦ q^m E(q)^a E(q^p)^b`; in particular it is analytic at `0`
  (`TauCeti.ModularForm.analyticAt_cuspFunction_etaQuotient_prime`).
* `TauCeti.ModularForm.qExpansion_etaQuotient_prime`: the `q`-expansion of `f` is
  `X^m P(X)^a P(X^p)^b`.
-/

public section

open Complex PowerSeries
open scoped Real Topology UpperHalfPlane

namespace TauCeti.ModularForm

variable {p : ℕ} {r : ℕ → ℤ} {a b m : ℕ}

/-- `q ↦ q^m E(q)^a E(q^p)^b` is analytic at `0`. -/
private theorem analyticAt_pow_mul_eulerFunction (p a b m : ℕ) :
    AnalyticAt ℂ (fun q : ℂ ↦ q ^ m * (eulerFunction q ^ a * eulerFunction (q ^ p) ^ b)) 0 :=
  (analyticAt_id.pow m).mul ((analyticAt_eulerFunction_zero.pow a).mul
    ((analyticAt_eulerFunction_comp_pow p).pow b))

/-- **An eta quotient of prime level as an Euler product.** For a prime `p` and natural exponents
`r 1 = a` and `r p = b` with `a + p b = 24 m`, the eta quotient `η(τ)^a η(pτ)^b` is
`q^m E(q)^a E(q^p)^b` in `q = e^{2π i τ}`, for the Euler function `E`. -/
theorem etaQuotient_prime_eq_eulerFunction (hp : p.Prime) (ha : r 1 = a) (hb : r p = b)
    (hm : a + p * b = 24 * m) (τ : ℍ) :
    etaQuotient p r τ = Function.Periodic.qParam 1 τ ^ m *
      (eulerFunction (Function.Periodic.qParam 1 τ) ^ a *
        eulerFunction (Function.Periodic.qParam 1 τ ^ p) ^ b) := by
  have hq : ‖Function.Periodic.qParam 1 (τ : ℂ)‖ < 1 :=
    Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
  have hq₁ : Function.Periodic.qParam 1 (τ : ℂ) = cexp (2 * π * I * τ) := by
    simp [Function.Periodic.qParam]
  have hpow : cexp (2 * π * I * ((p : ℂ) * τ)) = cexp (2 * π * I * τ) ^ p := by
    rw [← Complex.exp_natCast_mul]
    congr 1
    ring
  -- the prefactors `e^{2π i τ / 24}` of the two eta factors multiply to `q^m`
  have hpre : cexp (2 * π * I * τ / 24) ^ a * cexp (2 * π * I * ((p : ℂ) * τ) / 24) ^ b =
      cexp (2 * π * I * τ) ^ m := by
    simp only [← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    have h : (a : ℂ) + p * b = 24 * m := by exact_mod_cast hm
    linear_combination (2 * π * I * τ / 24) * h
  rw [etaQuotient_apply, hp.divisors, Finset.prod_pair hp.one_lt.ne, ha, hb, zpow_natCast,
    zpow_natCast, Nat.cast_one, one_mul, eta_eq_exp_mul_tprod, eta_eq_exp_mul_tprod,
    eulerFunction_eq_tprod hq, eulerFunction_eq_tprod (norm_pow_lt_one hq hp.ne_zero), hq₁, hpow,
    ← hpre]
  ring

/-- Near `q = 0` the cusp function of the eta quotient `η(τ)^a η(pτ)^b` of prime level, with
`a + p b = 24 m`, is `q ↦ q^m E(q)^a E(q^p)^b`. -/
theorem cuspFunction_etaQuotient_prime_eventuallyEq (hp : p.Prime) (ha : r 1 = a)
    (hb : r p = b) (hm : a + p * b = 24 * m) :
    UpperHalfPlane.cuspFunction 1 (fun τ : ℍ ↦ etaQuotient p r τ) =ᶠ[𝓝 0]
      fun q ↦ q ^ m * (eulerFunction q ^ a * eulerFunction (q ^ p) ^ b) := by
  rw [show (fun τ : ℍ ↦ etaQuotient p r τ) = fun τ : ℍ ↦
      (fun q : ℂ ↦ q ^ m * (eulerFunction q ^ a * eulerFunction (q ^ p) ^ b))
        (Function.Periodic.qParam 1 τ) from
    funext (etaQuotient_prime_eq_eulerFunction hp ha hb hm)]
  exact UpperHalfPlane.cuspFunction_comp_qParam_eventuallyEq one_pos
    (analyticAt_pow_mul_eulerFunction p a b m).continuousAt

/-- The cusp function of the eta quotient `η(τ)^a η(pτ)^b` of prime level, with
`a + p b = 24 m`, is analytic at `0`. -/
theorem analyticAt_cuspFunction_etaQuotient_prime (hp : p.Prime) (ha : r 1 = a)
    (hb : r p = b) (hm : a + p * b = 24 * m) :
    AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 (fun τ : ℍ ↦ etaQuotient p r τ)) 0 :=
  (analyticAt_pow_mul_eulerFunction p a b m).congr
    (cuspFunction_etaQuotient_prime_eventuallyEq hp ha hb hm).symm

/-- **The `q`-expansion of an eta quotient of prime level.** For a prime `p` and natural exponents
`r 1 = a` and `r p = b` with `a + p b = 24 m`, the `q`-expansion of `η(τ)^a η(pτ)^b` is
`X^m P(X)^a P(X^p)^b`, with `P` the pentagonal series. -/
theorem qExpansion_etaQuotient_prime (hp : p.Prime) (ha : r 1 = a) (hb : r p = b)
    (hm : a + p * b = 24 * m) :
    UpperHalfPlane.qExpansion 1 (fun τ : ℍ ↦ etaQuotient p r τ) =
      X ^ m * (pentagonalSeries ℂ ^ a * expand p hp.ne_zero (pentagonalSeries ℂ) ^ b) := by
  have hX : AnalyticAt ℂ (fun q : ℂ ↦ q) 0 := analyticAt_id
  have hE : AnalyticAt ℂ (fun q : ℂ ↦ eulerFunction (q ^ p)) 0 :=
    analyticAt_eulerFunction_comp_pow p
  have hE₀ : AnalyticAt ℂ (eulerFunction : ℂ → ℂ) 0 := analyticAt_eulerFunction_zero
  have hEa : AnalyticAt ℂ ((eulerFunction : ℂ → ℂ) ^ a) 0 := hE₀.pow a
  rw [UpperHalfPlane.qExpansion_eq_taylorSeries
      (analyticAt_cuspFunction_etaQuotient_prime hp ha hb hm),
    taylorSeries_congr (cuspFunction_etaQuotient_prime_eventuallyEq hp ha hb hm)]
  -- the pointwise product in the `Pi.mul`/`Pi.pow` form of `taylorSeries_mul`/`taylorSeries_pow`
  rw [show (fun q : ℂ ↦ q ^ m * (eulerFunction q ^ a * eulerFunction (q ^ p) ^ b)) =
      (fun q : ℂ ↦ q) ^ m * ((eulerFunction : ℂ → ℂ) ^ a *
        (fun q : ℂ ↦ eulerFunction (q ^ p)) ^ b) from
    funext fun q ↦ by simp only [Pi.mul_apply, Pi.pow_apply]]
  rw [taylorSeries_mul (hX.pow m) (hEa.mul (hE.pow b)), taylorSeries_mul hEa (hE.pow b),
    taylorSeries_pow hX, taylorSeries_pow hE₀, taylorSeries_pow hE,
    taylorSeries_id, taylorSeries_eulerFunction, taylorSeries_eulerFunction_comp_pow p hp.ne_zero]

end TauCeti.ModularForm
