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
public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic

/-!
# Eta products as Euler products, and their `q`-expansions

Let `p` be a prime and let `a`, `b` be natural numbers with `a + p b = 24 m`. The eta quotient
`f(τ) = η(τ)^a η(pτ)^b` is `q^m E(q)^a E(q^p)^b` in `q = e^{2π i τ}`, where
`E(q) = ∏ₙ (1 - qⁿ)` is the Euler function. So near `q = 0` the cusp function of `f` is
`q ↦ q^m E(q)^a E(q^p)^b`, and the `q`-expansion of `f` is `X^m P(X)^a P(X^p)^b`, where the
pentagonal series `P` is the Taylor series of `E`. Examples are the eta products
`η(τ)^r η(pτ)^r` with `r (p + 1) = 24`, such as `η(τ)² η(11τ)²` and `η(τ) η(23τ)`.

Let `w > 0` be real and `a b = 24`. Likewise `η(τ / w)^b = t E(t^a)^b` in `t = e^{2π i τ / (a w)}`,
so the Laurent expansion of `η(τ / w)^b` at period `a w` is `t P(t^a)^b`. An example is `η(τ / 2)²`
at period `24`.

## Main results

* `TauCeti.ModularForm.etaQuotient_prime_eq_eulerFunction`: `f = q^m E(q)^a E(q^p)^b`.
* `TauCeti.ModularForm.cuspFunction_etaQuotient_prime_eventuallyEq`: near `0` the cusp function
  of `f` is `q ↦ q^m E(q)^a E(q^p)^b`; in particular it is analytic at `0`
  (`TauCeti.ModularForm.analyticAt_cuspFunction_etaQuotient_prime`).
* `TauCeti.ModularForm.qExpansion_etaQuotient_prime`: the `q`-expansion of `f` is
  `X^m P(X)^a P(X^p)^b`.
* `TauCeti.ModularForm.qExpansion_discriminant`: the `q`-expansion of `Δ = η²⁴` is `X P(X)²⁴`.
* `TauCeti.ModularForm.eta_div_pow_eq_qParam_mul_eulerFunction_pow`: `η(τ / w)^b = t E(t^a)^b`.
* `TauCeti.ModularForm.laurentQExpansion_eta_div_pow`: the expansion of `η(τ / w)^b` at period
  `a w`; `TauCeti.ModularForm.laurentQExpansion_eta_div_two_sq` is the case of `η(τ / 2)²`.
-/

public section

open Complex PowerSeries
open scoped LaurentSeries ModularForm Real Topology UpperHalfPlane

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

/-- **The `q`-expansion of the modular discriminant** `Δ = q ∏_{n ≥ 1} (1 - qⁿ)²⁴` is
`X P(X)²⁴`, with `P` the pentagonal series. -/
theorem qExpansion_discriminant :
    UpperHalfPlane.qExpansion 1 _root_.ModularForm.discriminant = X * pentagonalSeries ℂ ^ 24 := by
  have h := qExpansion_etaQuotient_prime (r := Pi.single 1 24) (a := 24) (b := 0) (m := 1)
    Nat.prime_two (by simp) (by simp) (by norm_num)
  rw [pow_zero, mul_one, pow_one] at h
  rw [← h]
  congr 1 with τ
  rw [etaQuotient_single (by simp), Nat.cast_one, one_mul, _root_.ModularForm.discriminant]
  norm_cast

/-! ### Powers of `η(τ / w)` with exponent dividing `24` -/

/-- **A power of `η(τ / w)` as an Euler product.** For real `w ≥ 0` and `a b = 24`,
`η(τ / w)^b = e^{2π i τ / (a w)} E(e^{2π i τ / w})^b`, for the Euler function `E`. For example
`η(τ / 2)² = e^{2π i τ / 24} E(e^{π i τ})²`. -/
theorem eta_div_pow_eq_qParam_mul_eulerFunction_pow {w : ℝ} (hw : 0 ≤ w) {a b : ℕ}
    (hab : a * b = 24) (τ : ℍ) :
    η ((τ : ℂ) / w) ^ b =
      Function.Periodic.qParam (a * w) τ * eulerFunction (Function.Periodic.qParam w τ) ^ b := by
  have hab' : (a : ℂ) * b = 24 := by exact_mod_cast hab
  have hb : (b : ℂ) ≠ 0 := right_ne_zero_of_mul (hab' ▸ OfNat.ofNat_ne_zero 24)
  obtain rfl | hw := hw.eq_or_lt
  · -- `τ / 0 = 0`, and `η 0` and `E 1` are both zero.
    simp [Function.Periodic.qParam, Nat.cast_ne_zero.mp hb]
  have hq : cexp (2 * π * I * ((τ : ℂ) / w)) = Function.Periodic.qParam w τ := by
    rw [Function.Periodic.qParam, mul_div_assoc]
  rw [eta_eq_exp_mul_tprod, hq,
    ← eulerFunction_eq_tprod (Function.Periodic.norm_qParam_lt_one hw τ.im_pos), mul_pow,
    ← Complex.exp_natCast_mul, Function.Periodic.qParam]
  congr 2
  push_cast
  rw [← hab']
  field_simp

/-- **The expansion of `η(τ / w)^b` at period `a w`**, for real `w > 0` and `a b = 24`: in
`t = e^{2π i τ / (a w)}` it is `t P(t^a)^b`, with `P` the pentagonal series. -/
theorem laurentQExpansion_eta_div_pow {w : ℝ} (hw : 0 < w) {a : ℕ+} {b : ℕ}
    (hab : (a : ℕ) * b = 24) :
    TauCeti.UpperHalfPlane.laurentQExpansion ((a : ℕ) * w) (fun τ : ℍ ↦ η (τ / w) ^ b) =
      HahnSeries.single 1 1 *
        LaurentSeries.expand ℂ a ((pentagonalSeries ℂ ^ b : ℂ⟦X⟧) : ℂ⸨X⸩) := by
  have hE := analyticAt_eulerFunction_zero (𝕜 := ℂ)
  have hEb : AnalyticAt ℂ ((eulerFunction : ℂ → ℂ) ^ b) 0 := hE.pow b
  have hev := TauCeti.UpperHalfPlane.cuspFunction_comp_qParam_eventuallyEq hw hEb.continuousAt
  have han := hEb.congr hev.symm
  have h := TauCeti.UpperHalfPlane.laurentQExpansion_qParam_zpow_mul_pnat_mul hw
    ((TauCeti.UpperHalfPlane.periodic_qParam_comp_ofComplex (h := w)).comp
      ((eulerFunction : ℂ → ℂ) ^ b)) han.meromorphicAt a 1
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt han,
    TauCeti.UpperHalfPlane.qExpansion_eq_taylorSeries han, taylorSeries_congr hev,
    taylorSeries_pow hE, taylorSeries_eulerFunction] at h
  rw [← h]
  congr 1 with τ
  rw [eta_div_pow_eq_qParam_mul_eulerFunction_pow hw.le hab, zpow_one, Pi.pow_apply]

/-- The expansion of `η(τ / 2)²` at period `24`: in `t = e^{2π i τ / 24}` it is `t P(t¹²)²`, with
`P` the pentagonal series. -/
theorem laurentQExpansion_eta_div_two_sq :
    TauCeti.UpperHalfPlane.laurentQExpansion 24 (fun τ : ℍ ↦ η (τ / 2) ^ 2) =
      HahnSeries.single 1 1 *
        LaurentSeries.expand ℂ 12 ((pentagonalSeries ℂ ^ 2 : ℂ⟦X⟧) : ℂ⸨X⸩) := by
  have h := laurentQExpansion_eta_div_pow two_pos (a := 12) (b := 2) (by norm_num)
  rw [show (((12 : ℕ+) : ℕ) : ℝ) * 2 = 24 by norm_num] at h
  exact_mod_cast h

end TauCeti.ModularForm
