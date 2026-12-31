/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.EulerProduct.PowerSeries
public import TauCeti.NumberTheory.KloostermanSum.GammaFactor
public import TauCeti.NumberTheory.KloostermanSum.LocalFactor
import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.NumberTheory.ArithmeticFunction.LFunction
import TauCeti.NumberTheory.LSeries.Twist
import TauCeti.RingTheory.PowerSeries.Geometric.Basic

/-!
# The completed `L`-functions of the Kloosterman moment motives

Fresán, Sabbah and Yu [FSY, §1.1] attach to the `k`-th symmetric-power moments of the rank-two
Kloosterman sums an `L`-function, the Euler product of the local factors
`TauCeti.kloostermanOddEulerFactor` (odd `k`) and `TauCeti.kloostermanEvenEulerFactor` (even `k`,
over the odd primes), and complete it by a power of the conductor and the gamma factor
`G_d(s) = π^{-ds/2} ∏_{j=1}^d Γ((s - j)/2)` (`TauCeti.kloostermanGammaFactor`), where `d` is the
dimension `d_k = ⌊(k - 1)/2⌋ - δ_{4 ∣ k}` of the moment motive:

* for odd `k`, `Λ_k(s) = N_k^{s/2} G_{d_k}(s) L_k(s)`, with `N_k` the odd conductor
  `TauCeti.kloostermanOddConductor k` and `d_k = (k - 1)/2` [FSY, Theorem 1.2];
* for even `k`, `Λ'_k(s) = (N'_k)^{s/2} G_{d_k}(s) L'_k(s)`, with `N'_k` the odd part
  `TauCeti.kloostermanEvenConductor k` of the conductor and `L'_k` the Euler product over the odd
  primes [FSY, Theorem 1.3]. The full completed function also has a factor at `2`, whose conductor
  exponent and Euler factor are not known explicitly.

The `L`-function is the `L`-series of the formal Euler product
`ArithmeticFunction.eulerProduct` of the local factors, whose `n`-th coefficient is
`∏_{p^j ∥ n} [T^j] L_k(p; T)`. Where this `L`-series converges absolutely, it is the product of the
local factors evaluated at `p^{-s}`. Fresán, Sabbah and Yu prove that `Λ_k` and `Λ'_k` continue
meromorphically to `ℂ` and satisfy functional equations under `s ↦ k + 2 - s`; this needs the
potential automorphy of the moment motives and is not proved here.

This file proves the formal properties of the completed functions: the Euler product, the effect
of removing finitely many Euler factors, the comparison with the standard completion by the real
gamma factors `Γ_ℝ(s - j)`, and the low cases. For `k = 1, 2, 4` the moment motive is zero and the
completed function is `1`. For `k = 3` the completed function is a Dirichlet `L`-function:
`Λ_3(s) = 3^{s/2} π^{-s/2} Γ((s - 1)/2) L(s - 2, χ_{-3})`, where `χ_{-3}(n) = (n | 3)` is the
character of `ℚ(√-3)`.

## Main definitions

* `TauCeti.kloostermanMiddleDim k`: the dimension `d_k` of the moment motive.
* `TauCeti.kloostermanOddLFunction k s`, `TauCeti.kloostermanEvenLFunction k s`: the `L`-functions
  `L_k(s)` and `L'_k(s)`.
* `TauCeti.kloostermanOddCompletedLFunction k s`, `TauCeti.kloostermanEvenCompletedLFunction k s`:
  the completed functions `Λ_k(s)` and `Λ'_k(s)`.

## Main results

* `TauCeti.hasProd_kloostermanOddLFunction`, `TauCeti.hasProd_kloostermanEvenLFunction`: the Euler
  products.
* `TauCeti.kloostermanOddCompletedLFunction_eq_prod_mul`,
  `TauCeti.kloostermanEvenCompletedLFunction_eq_prod_mul`: removing the Euler factors at a finite
  set of primes.
* `TauCeti.cpow_mul_prod_Gammaℝ_mul_kloostermanOddLFunction`,
  `TauCeti.cpow_mul_prod_Gammaℝ_mul_kloostermanEvenLFunction`: the standard completion by
  `∏_{j=1}^{d} Γ_ℝ(s - j)` is `π^{d(d+1)/4}` times the completed function.
* `TauCeti.kloostermanOddCompletedLFunction_one`, `TauCeti.kloostermanEvenCompletedLFunction_two`,
  `TauCeti.kloostermanEvenCompletedLFunction_four`: `Λ_1 = Λ'_2 = Λ'_4 = 1`.
* `TauCeti.kloostermanOddLFunction_three`, `TauCeti.kloostermanOddCompletedLFunction_three`:
  `L_3(s) = L(s - 2, χ_{-3})` and `Λ_3(s) = 3^{s/2} π^{-s/2} Γ((s - 1)/2) L(s - 2, χ_{-3})`.

## References

* [FSY] J. Fresán, C. Sabbah and J.-D. Yu, *Hodge theory of Kloosterman connections*, Duke Math.
  J. **171** (2022), 1649–1747, §1.1 (Theorems 1.2 and 1.3), (4.13) for `d_k`, and (5.13)–(5.14)
  and (5.22) for the Euler factors and conductors.
-/

public section

noncomputable section

open Complex PowerSeries Finset ArithmeticFunction

namespace TauCeti

/-! ### The dimension of the moment motive -/

/-- The dimension `d_k = ⌊(k - 1)/2⌋ - δ_{4 ∣ k}` of the `k`-th moment motive for `k ≥ 1`
[FSY, (4.13)]: the number of gamma factors in its completed `L`-function. It unfolds by
`kloostermanMiddleDim_def`. -/
def kloostermanMiddleDim (k : ℕ) : ℕ :=
  (k - 1) / 2 - if 4 ∣ k then 1 else 0

theorem kloostermanMiddleDim_def (k : ℕ) :
    kloostermanMiddleDim k = (k - 1) / 2 - if 4 ∣ k then 1 else 0 :=
  (rfl)

/-- For odd `k` the dimension of the moment motive is `(k - 1)/2`. -/
theorem kloostermanMiddleDim_of_odd {k : ℕ} (hk : Odd k) :
    kloostermanMiddleDim k = (k - 1) / 2 := by
  rw [kloostermanMiddleDim_def, ite_eq_right fun h ↦ (Nat.not_even_iff_odd.mpr hk)
    (even_iff_two_dvd.mpr ((by norm_num : 2 ∣ 4).trans h)), Nat.sub_zero]

/-! ### The `L`-functions -/

/-- The `L`-function `L_k(s)` of the `k`-th odd moment motive: the `L`-series of the formal Euler
product of the Euler factors `kloostermanOddEulerFactor k p` over all primes `p`. It unfolds by
`kloostermanOddLFunction_def`, and where it converges absolutely it is the product of the local
factors (`hasProd_kloostermanOddLFunction`). -/
def kloostermanOddLFunction (k : ℕ) (s : ℂ) : ℂ :=
  LSeries (eulerProduct fun q : Nat.Primes ↦ ofPowerSeries q (kloostermanOddEulerFactor k q)) s

theorem kloostermanOddLFunction_def (k : ℕ) (s : ℂ) :
    kloostermanOddLFunction k s =
      LSeries (eulerProduct fun q : Nat.Primes ↦ ofPowerSeries q (kloostermanOddEulerFactor k q))
        s :=
  (rfl)

/-- The `L`-function `L'_k(s)` of the `k`-th even moment motive away from `2`: the `L`-series of the
formal Euler product of the Euler factors `kloostermanEvenEulerFactor k p` over the odd primes
`p`. It unfolds by `kloostermanEvenLFunction_def`, and where it converges absolutely it is the
product of the local factors (`hasProd_kloostermanEvenLFunction`). -/
def kloostermanEvenLFunction (k : ℕ) (s : ℂ) : ℂ :=
  LSeries (eulerProduct fun q : Nat.Primes ↦ ofPowerSeries q (kloostermanEvenEulerFactor k q)) s

theorem kloostermanEvenLFunction_def (k : ℕ) (s : ℂ) :
    kloostermanEvenLFunction k s =
      LSeries (eulerProduct fun q : Nat.Primes ↦ ofPowerSeries q (kloostermanEvenEulerFactor k q))
        s :=
  (rfl)

/-- **The Euler product of `L_k`.** Where the `L`-series converges absolutely, `L_k(s)` is the
product over all primes of the local factors `∑_j [T^j] L_k(p; T) p^{-js}`. -/
theorem hasProd_kloostermanOddLFunction {k : ℕ} {s : ℂ}
    (hs : LSeriesSummable
      (eulerProduct fun q : Nat.Primes ↦ ofPowerSeries q (kloostermanOddEulerFactor k q)) s) :
    HasProd (fun p : Nat.Primes ↦
        ∑' j, coeff j (kloostermanOddEulerFactor k p) * (((p : ℕ) : ℂ) ^ (-s)) ^ j)
      (kloostermanOddLFunction k s) :=
  LSeries_eulerProduct_ofPowerSeries_hasProd
    (fun p _ ↦ constantCoeff_kloostermanOddEulerFactor k p) hs

/-- **The Euler product of `L'_k`.** Where the `L`-series converges absolutely, `L'_k(s)` is the
product over all primes of the local factors `∑_j [T^j] L_k(p; T) p^{-js}`, the factor at `2`
being `1`. -/
theorem hasProd_kloostermanEvenLFunction {k : ℕ} {s : ℂ}
    (hs : LSeriesSummable
      (eulerProduct fun q : Nat.Primes ↦ ofPowerSeries q (kloostermanEvenEulerFactor k q)) s) :
    HasProd (fun p : Nat.Primes ↦
        ∑' j, coeff j (kloostermanEvenEulerFactor k p) * (((p : ℕ) : ℂ) ^ (-s)) ^ j)
      (kloostermanEvenLFunction k s) :=
  LSeries_eulerProduct_ofPowerSeries_hasProd
    (fun p _ ↦ constantCoeff_kloostermanEvenEulerFactor k p) hs

/-- For `k = 1` every Euler factor is `1`, and `L_1 = 1`. -/
@[simp]
theorem kloostermanOddLFunction_one : kloostermanOddLFunction 1 = 1 := by
  funext s
  simp only [kloostermanOddLFunction_def, kloostermanOddEulerFactor_one, Pi.one_apply, map_one,
    eulerProduct_one, ArithmeticFunction.one_eq_delta, LSeries_delta]

/-- For `k = 2` every Euler factor is `1`, and `L'_2 = 1`. -/
@[simp]
theorem kloostermanEvenLFunction_two : kloostermanEvenLFunction 2 = 1 := by
  funext s
  simp only [kloostermanEvenLFunction_def, kloostermanEvenEulerFactor_two, Pi.one_apply, map_one,
    eulerProduct_one, ArithmeticFunction.one_eq_delta, LSeries_delta]

/-- For `k = 4` every Euler factor is `1`, and `L'_4 = 1`. -/
@[simp]
theorem kloostermanEvenLFunction_four : kloostermanEvenLFunction 4 = 1 := by
  funext s
  simp only [kloostermanEvenLFunction_def, kloostermanEvenEulerFactor_four, Pi.one_apply, map_one,
    eulerProduct_one, ArithmeticFunction.one_eq_delta, LSeries_delta]

/-- **The third moment `L`-function** is a shifted Dirichlet `L`-function:
`L_3(s) = L(s - 2, χ_{-3})`, where `χ_{-3}(n) = (n | 3)`. Its Euler factor at `p` is
`(1 - (p | 3) p² p^{-s})⁻¹`. -/
theorem kloostermanOddLFunction_three (s : ℂ) :
    kloostermanOddLFunction 3 s = LSeries (fun n ↦ (legendreSym 3 n : ℂ)) (s - 2) := by
  -- `n ↦ (n | 3) n²` is multiplicative, so it is determined by its values at prime powers
  have hf : ∀ {n : ℕ}, n ≠ 0 → (legendreSym 3 n : ℂ) * (n : ℂ) ^ 2 =
      n.factorization.prod fun p j ↦ (legendreSym 3 (p ^ j : ℕ) : ℂ) * ((p ^ j : ℕ) : ℂ) ^ 2 :=
    Nat.multiplicative_factorization (fun m : ℕ ↦ (legendreSym 3 m : ℂ) * (m : ℂ) ^ 2)
      (fun a b _ ↦ by simp only [Nat.cast_mul, legendreSym.mul, Int.cast_mul]; ring) (by simp)
  rw [kloostermanOddLFunction_def, ← TauCeti.LSeries.LSeries_mul_natCast_cpow]
  refine LSeries_congr (fun {n} hn ↦ ?_) s
  rw [eulerProduct_ofPowerSeries_apply (fun p _ ↦ constantCoeff_kloostermanOddEulerFactor 3 p) hn,
    cpow_ofNat, hf hn]
  refine Finsupp.prod_congr fun p hp ↦ ?_
  have := Fact.mk (Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp))
  have hgeom (a : ℂ) : (1 - C a * X)⁻¹ = mk fun n ↦ a ^ n :=
    ((eq_inv_iff_mul_eq_one (by simp)).mpr (powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one a)).symm
  have hχ := map_pow (legendreSym.hom 3) (p : ℤ) (n.factorization p)
  rw [legendreSym.hom_apply, legendreSym.hom_apply] at hχ
  simp only [kloostermanOddEulerFactor_three, hgeom, coeff_mk, Nat.cast_pow, hχ, Int.cast_pow]
  ring

/-! ### The completed `L`-functions -/

/-- The completed `L`-function `Λ_k(s) = N_k^{s/2} G_{(k-1)/2}(s) L_k(s)` of the `k`-th odd moment
motive [FSY, Theorem 1.2], with the odd conductor `N_k = kloostermanOddConductor k` and the gamma
factor `kloostermanGammaFactor`. The power `N_k^{s/2}` is taken with the real logarithm of `N_k`.
It unfolds by `kloostermanOddCompletedLFunction_def`. -/
def kloostermanOddCompletedLFunction (k : ℕ) (s : ℂ) : ℂ :=
  (kloostermanOddConductor k : ℂ) ^ (s / 2) * kloostermanGammaFactor ((k - 1) / 2) s *
    kloostermanOddLFunction k s

theorem kloostermanOddCompletedLFunction_def (k : ℕ) (s : ℂ) :
    kloostermanOddCompletedLFunction k s =
      (kloostermanOddConductor k : ℂ) ^ (s / 2) * kloostermanGammaFactor ((k - 1) / 2) s *
        kloostermanOddLFunction k s :=
  (rfl)

/-- The completed `L`-function `Λ'_k(s) = (N'_k)^{s/2} G_{d_k}(s) L'_k(s)` of the `k`-th even moment
motive away from `2` [FSY, Theorem 1.3], with the odd part `N'_k = kloostermanEvenConductor k` of
the conductor and `d_k = kloostermanMiddleDim k`. The power `(N'_k)^{s/2}` is taken with the real
logarithm of `N'_k`. It unfolds by `kloostermanEvenCompletedLFunction_def`. -/
def kloostermanEvenCompletedLFunction (k : ℕ) (s : ℂ) : ℂ :=
  (kloostermanEvenConductor k : ℂ) ^ (s / 2) * kloostermanGammaFactor (kloostermanMiddleDim k) s *
    kloostermanEvenLFunction k s

theorem kloostermanEvenCompletedLFunction_def (k : ℕ) (s : ℂ) :
    kloostermanEvenCompletedLFunction k s =
      (kloostermanEvenConductor k : ℂ) ^ (s / 2) *
        kloostermanGammaFactor (kloostermanMiddleDim k) s * kloostermanEvenLFunction k s :=
  (rfl)

/-- **Removing finitely many Euler factors from `Λ_k`.** Let `S` be a finite set of primes. Where
the `L`-series converges absolutely, `Λ_k(s)` is the product of the local factors at the primes of
`S` and the completed function built from the Euler product over the primes outside `S`. -/
theorem kloostermanOddCompletedLFunction_eq_prod_mul {k : ℕ} {s : ℂ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime)
    (hs : LSeriesSummable
      (eulerProduct fun q : Nat.Primes ↦ ofPowerSeries q (kloostermanOddEulerFactor k q)) s) :
    kloostermanOddCompletedLFunction k s =
      (∏ p ∈ S, ∑' j, coeff j (kloostermanOddEulerFactor k p) * ((p : ℂ) ^ (-s)) ^ j) *
        ((kloostermanOddConductor k : ℂ) ^ (s / 2) * kloostermanGammaFactor ((k - 1) / 2) s *
          LSeries (eulerProduct fun q : Nat.Primes ↦
            ofPowerSeries q (if (q : ℕ) ∈ S then 1 else kloostermanOddEulerFactor k q)) s) := by
  rw [kloostermanOddCompletedLFunction_def, kloostermanOddLFunction_def,
    LSeries_eulerProduct_ofPowerSeries_eq_prod_mul
      (fun p _ ↦ constantCoeff_kloostermanOddEulerFactor k p) hS hs]
  ring

/-- **Removing finitely many Euler factors from `Λ'_k`.** Let `S` be a finite set of primes. Where
the `L`-series converges absolutely, `Λ'_k(s)` is the product of the local factors at the primes of
`S` and the completed function built from the Euler product over the primes outside `S`. -/
theorem kloostermanEvenCompletedLFunction_eq_prod_mul {k : ℕ} {s : ℂ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime)
    (hs : LSeriesSummable
      (eulerProduct fun q : Nat.Primes ↦ ofPowerSeries q (kloostermanEvenEulerFactor k q)) s) :
    kloostermanEvenCompletedLFunction k s =
      (∏ p ∈ S, ∑' j, coeff j (kloostermanEvenEulerFactor k p) * ((p : ℂ) ^ (-s)) ^ j) *
        ((kloostermanEvenConductor k : ℂ) ^ (s / 2) *
          kloostermanGammaFactor (kloostermanMiddleDim k) s *
          LSeries (eulerProduct fun q : Nat.Primes ↦
            ofPowerSeries q (if (q : ℕ) ∈ S then 1 else kloostermanEvenEulerFactor k q)) s) := by
  rw [kloostermanEvenCompletedLFunction_def, kloostermanEvenLFunction_def,
    LSeries_eulerProduct_ofPowerSeries_eq_prod_mul
      (fun p _ ↦ constantCoeff_kloostermanEvenEulerFactor k p) hS hs]
  ring

/-- **The standard completion of `L_k`.** Completing `L_k` by the real gamma factors
`∏_{j=1}^{d} Γ_ℝ(s - j)`, `d = (k - 1)/2`, instead of `G_d` gives `π^{d(d+1)/4} Λ_k(s)`. The
constant does not change the functional equation. -/
theorem cpow_mul_prod_Gammaℝ_mul_kloostermanOddLFunction (k : ℕ) (s : ℂ) :
    (kloostermanOddConductor k : ℂ) ^ (s / 2) * (∏ j ∈ Icc 1 ((k - 1) / 2), Gammaℝ (s - j)) *
        kloostermanOddLFunction k s =
      (Real.pi : ℂ) ^ ((((k - 1) / 2 : ℕ) : ℂ) * (((k - 1) / 2 : ℕ) + 1) / 4) *
        kloostermanOddCompletedLFunction k s := by
  rw [prod_Gammaℝ_sub_natCast, kloostermanOddCompletedLFunction_def]
  ring

/-- **The standard completion of `L'_k`.** Completing `L'_k` by the real gamma factors
`∏_{j=1}^{d} Γ_ℝ(s - j)`, `d = d_k`, instead of `G_d` gives `π^{d(d+1)/4} Λ'_k(s)`. The constant
does not change the functional equation. -/
theorem cpow_mul_prod_Gammaℝ_mul_kloostermanEvenLFunction (k : ℕ) (s : ℂ) :
    (kloostermanEvenConductor k : ℂ) ^ (s / 2) *
        (∏ j ∈ Icc 1 (kloostermanMiddleDim k), Gammaℝ (s - j)) * kloostermanEvenLFunction k s =
      (Real.pi : ℂ) ^ ((kloostermanMiddleDim k : ℂ) * (kloostermanMiddleDim k + 1) / 4) *
        kloostermanEvenCompletedLFunction k s := by
  rw [prod_Gammaℝ_sub_natCast, kloostermanEvenCompletedLFunction_def]
  ring

/-- For `k = 1` the moment motive is zero, and `Λ_1 = 1`. -/
@[simp]
theorem kloostermanOddCompletedLFunction_one : kloostermanOddCompletedLFunction 1 = 1 := by
  funext s
  have h : kloostermanOddConductor 1 = 1 := by
    rw [kloostermanOddConductor_def]
    exact prod_eq_one fun p hp ↦ by grind [Nat.not_prime_zero, Nat.not_prime_one]
  simp [kloostermanOddCompletedLFunction_def, h]

/-- The odd part of the even conductor is trivial for `k ≤ 4`: `⌊k/(2p)⌋ = 0` for every odd
prime `p`. -/
private theorem kloostermanEvenConductor_eq_one_of_le_four {k : ℕ} (hk : k ≤ 4) :
    kloostermanEvenConductor k = 1 := by
  rw [kloostermanEvenConductor_def]
  refine prod_eq_one fun p hp ↦ ?_
  rw [mem_filter, mem_range] at hp
  have := hp.2.1.two_le
  have : p ≠ 2 := hp.2.2
  rw [Nat.div_eq_of_lt (by omega), pow_zero]

/-- For `k = 2` the moment motive is zero, and `Λ'_2 = 1`. -/
@[simp]
theorem kloostermanEvenCompletedLFunction_two : kloostermanEvenCompletedLFunction 2 = 1 := by
  funext s
  rw [kloostermanEvenCompletedLFunction_def,
    kloostermanEvenConductor_eq_one_of_le_four (by norm_num),
    show kloostermanMiddleDim 2 = 0 by decide, kloostermanEvenLFunction_two]
  simp

/-- For `k = 4` the moment motive is zero, and `Λ'_4 = 1`. -/
@[simp]
theorem kloostermanEvenCompletedLFunction_four : kloostermanEvenCompletedLFunction 4 = 1 := by
  funext s
  rw [kloostermanEvenCompletedLFunction_def, kloostermanEvenConductor_eq_one_of_le_four le_rfl,
    show kloostermanMiddleDim 4 = 0 by decide, kloostermanEvenLFunction_four]
  simp

/-- **The third completed moment `L`-function**:
`Λ_3(s) = 3^{s/2} π^{-s/2} Γ((s - 1)/2) L(s - 2, χ_{-3})`, where `χ_{-3}(n) = (n | 3)`. The
conductor is `N_3 = 3` and the motive has dimension `1`. -/
theorem kloostermanOddCompletedLFunction_three (s : ℂ) :
    kloostermanOddCompletedLFunction 3 s =
      (3 : ℂ) ^ (s / 2) * (Real.pi : ℂ) ^ (-s / 2) * Gamma ((s - 1) / 2) *
        LSeries (fun n ↦ (legendreSym 3 n : ℂ)) (s - 2) := by
  have hΘ : #(kloostermanThetaMinus 3 3) = 1 := by
    have h := card_kloostermanThetaPlus_add_card_kloostermanThetaMinus (k := 3) (p := 3)
      (by norm_num)
    rwa [kloostermanThetaPlus_eq_empty_of_lt_sq (by norm_num), card_empty, zero_add] at h
  have hN : kloostermanOddConductor 3 = 3 := by
    rw [kloostermanOddConductor_def, show (range 4).filter (fun p ↦ p.Prime ∧ p ≠ 2) = {3} by
      decide, prod_singleton, hΘ, pow_one]
  rw [kloostermanOddCompletedLFunction_def, hN, kloostermanOddLFunction_three,
    show (3 - 1) / 2 = 0 + 1 from rfl, kloostermanGammaFactor_succ, kloostermanGammaFactor_zero,
    Pi.one_apply, Nat.cast_zero, zero_add, mul_one, Nat.cast_ofNat]
  ring

end TauCeti
