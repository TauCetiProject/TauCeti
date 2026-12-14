/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Factorial.Taylor

import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import TauCeti.RingTheory.Polynomial.Cyclotomic.Basic
import TauCeti.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Root values and Taylor coefficients of factorial series: reference values

Kontsevich's element `F = ∑_{n ≥ 0} P_n` of the full completion over `ℤ` takes the values
`F(1) = 1` and `F(-1) = 3` in every ring (`TauCeti.CycloCompletion.evalRoot_one_kontsevich` and
`TauCeti.CycloCompletion.evalRoot_neg_one_kontsevich`), and `F(i) = 8 - 3i` at the complex root of
unity of order four. At every root `ζ` of `Φ_3`
in any ring, for instance the universal root of `ℤ[q]/(Φ_3)`, it takes the value `5 - ζ`. Likewise
`F(ζ) = 9 - 5ζ - 3ζ²` at every root of `Φ_5` and `F(ζ) = 17 - 13ζ` at every root of `Φ_6`. Each
value is a sum over the first `n` terms at a root of `Φ_n`.

Its Taylor expansion at `1` begins `1 - X + 2 X ^ 2 - 5 X ^ 3 + 15 X ^ 4`, with the Fishburn numbers
`1, 1, 2, 5, 15` up to sign as coefficients, and at `-1` it begins `3 + 11 X + 72 X ^ 2`. Summing
the terms `P_m` with `m ≤ k` suffices to compute the `k`th coefficient at `1`. Summing the
terms `P_m` with `m < 2 (k + 1)` suffices to compute the `k`th coefficient at `-1`. The truncation
at `6` gives all three coefficients, beyond the bounds `2` and `4` of the first two; the check
computes them modulo `X ^ 3`. In characteristic two a shorter truncation can suffice, as
`Φ_2 = q + 1` divides `P_1 = 1 - q` over `𝔽_2`.

Zagier tabulates these values at the roots of unity of orders one to four (§5). He gives the
expansions of `F(ζ (1 - x))` at `ζ = 1` (§2, (24)) and at `ζ = -1` (§5). At `-1` his `x` is our
`X = q + 1`; at `1` it is `-X`.

## References

* D. Zagier, *Vassiliev invariants and a strange identity related to the Dedekind eta-function*,
  Topology **40** (2001), 945–960, §§2 and 5.
* The On-Line Encyclopedia of Integer Sequences, A022493 (the Fishburn numbers).
-/

public section

open Finset Polynomial

namespace TauCeti.Examples

open CycloCompletion

/-- Root values of Kontsevich's element from a finite polynomial identity: if the first `n` terms
`P_0 + ⋯ + P_{n-1}` are `r` plus a multiple of `Φ_n` over `ℤ`, then `F(ζ) = r(ζ)` at every root `ζ`
of `Φ_n` in any ring. -/
theorem evalRoot_kontsevich_eq_aeval {B : Type*} [Ring B] {n : ℕ} (hn : 0 < n) (ζ : B)
    (hζ : aeval ζ (cyclotomic n ℤ) = 0) {r c : ℤ[X]}
    (h : ∑ m ∈ range n, factorialPoly ℤ m = r + c * cyclotomic n ℤ) :
    evalRoot (S := {m | 0 < m}) hn ζ hζ (kontsevich ℤ) = aeval ζ r := by
  rw [kontsevich_def, evalRoot_factorialSeries]
  simp only [map_one, one_mul]
  rw [← map_sum, h]
  simp only [map_add, map_mul, hζ, mul_zero, add_zero]

/-- Taylor coefficients of Kontsevich's element at an integer root of `Φ_n`: the `k`th coefficient
is that of the Taylor shift of the truncation `P_0 + ⋯ + P_{N-1}`, for every `N ≥ n (k + 1)`. -/
theorem coeff_taylorAt_kontsevich_eq_taylor {n : ℕ} (hn : 0 < n) (a : ℤ)
    (ha : aeval a (cyclotomic n ℤ) = 0) {k N : ℕ} (hN : n * (k + 1) ≤ N) :
    PowerSeries.coeff k (taylorAt (S := {m | 0 < m}) hn a ha (kontsevich ℤ)) =
      (taylor a (∑ m ∈ range N, 1 * factorialPoly ℤ m)).coeff k := by
  rw [kontsevich_def, coeff_taylorAt_factorialSeries_of_le hn a ha _ hN, taylor_coeff,
    coe_aeval_eq_eval]

/-- `F(1) = 1`, `F(-1) = 3` and `F(i) = 8 - 3i`. At `i`, where `i ^ 2 = -1` and `i ^ 3 = -i`, the
sum `P_0 + P_1 + P_2 + P_3` is `1 + (1 - i) + 2 (1 - i) + 2 (1 - i) (1 + i)`, and
`(1 - i) (1 + i) = 2`. -/
example :
    evalRoot (S := {n | 0 < n}) (n := 1) (by simp) (1 : ℂ) (by simp) (kontsevich ℤ) = 1 ∧
      evalRoot (S := {n | 0 < n}) (n := 2) (by simp) (-1 : ℂ) (by simp) (kontsevich ℤ) = 3 ∧
      evalRoot (S := {n | 0 < n}) (n := 4) (by simp) Complex.I
          Complex.isPrimitiveRoot_I.aeval_cyclotomic (kontsevich ℤ) = 8 - 3 * Complex.I := by
  refine ⟨evalRoot_one_kontsevich, evalRoot_neg_one_kontsevich, ?_⟩
  rw [kontsevich_def, evalRoot_factorialSeries]
  simp only [sum_range_succ, sum_range_zero, factorialPoly_succ, factorialPoly_zero, map_one,
    map_mul, map_sub, map_pow, aeval_X, zero_add, Nat.reduceAdd, pow_one, Complex.I_sq,
    Complex.I_pow_three]
  linear_combination (-2 : ℂ) * Complex.I_sq

/-- `F(ζ) = 5 - ζ` at every root `ζ` of `Φ_3` in any ring, for instance at the universal root of
`ℤ[q]/(Φ_3)`: over `ℤ`, `P_0 + P_1 + P_2 = 5 - q + (q - 2) Φ_3`. -/
example {B : Type*} [Ring B] (ζ : B) (hζ : aeval ζ (cyclotomic 3 ℤ) = 0) :
    evalRoot (S := {n | 0 < n}) (n := 3) (by simp) ζ hζ (kontsevich ℤ) = 5 - ζ := by
  have h : ∑ m ∈ range 3, factorialPoly ℤ m = 5 - X + (X - 2) * cyclotomic 3 ℤ := by
    simp only [sum_range_succ, sum_range_zero, factorialPoly_succ, factorialPoly_zero,
      cyclotomic_three]
    ring
  rw [evalRoot_kontsevich_eq_aeval (by simp) ζ hζ h]
  simp [map_ofNat]

/-- `F(ζ) = 9 - 5ζ - 3ζ²` at every root `ζ` of `Φ_5` in any ring: over `ℤ`,
`P_0 + ⋯ + P_4 = 9 - 5q - 3q² + (q⁶ - 2q⁵ + q³ - q² + 5q - 4) Φ_5`. -/
example {B : Type*} [Ring B] (ζ : B) (hζ : aeval ζ (cyclotomic 5 ℤ) = 0) :
    evalRoot (S := {n | 0 < n}) (n := 5) (by simp) ζ hζ (kontsevich ℤ) =
      9 - 5 * ζ - 3 * ζ ^ 2 := by
  have h : ∑ m ∈ range 5, factorialPoly ℤ m = 9 - 5 * X - 3 * X ^ 2 +
      (X ^ 6 - 2 * X ^ 5 + X ^ 3 - X ^ 2 + 5 * X - 4) * cyclotomic 5 ℤ := by
    simp only [sum_range_succ, sum_range_zero, factorialPoly_succ, factorialPoly_zero,
      cyclotomic_five]
    ring
  rw [evalRoot_kontsevich_eq_aeval (by simp) ζ hζ h]
  simp [map_ofNat]

/-- `F(ζ) = 17 - 13ζ` at every root `ζ` of `Φ_6` in any ring: over `ℤ`, `P_0 + ⋯ + P_5` is
`17 - 13q` modulo `Φ_6 = q² - q + 1`. -/
example {B : Type*} [Ring B] (ζ : B) (hζ : aeval ζ (cyclotomic 6 ℤ) = 0) :
    evalRoot (S := {n | 0 < n}) (n := 6) (by simp) ζ hζ (kontsevich ℤ) = 17 - 13 * ζ := by
  have h : ∑ m ∈ range 6, factorialPoly ℤ m = 17 - 13 * X +
      (-X ^ 13 + 2 * X ^ 11 + 2 * X ^ 10 - 2 * X ^ 8 - 4 * X ^ 7 - 4 * X ^ 6 + X ^ 5 +
        5 * X ^ 4 + 8 * X ^ 3 + 4 * X ^ 2 - 3 * X - 11) * cyclotomic 6 ℤ := by
    simp only [sum_range_succ, sum_range_zero, factorialPoly_succ, factorialPoly_zero,
      cyclotomic_six]
    ring
  rw [evalRoot_kontsevich_eq_aeval (by simp) ζ hζ h]
  simp [map_ofNat]

/-- In characteristic two the cutoff `n ≤ N` is not needed: `Φ_2 = q + 1` divides `P_1 = 1 - q`
over `𝔽_2`, so the value of a factorial series at a root of `Φ_2` is its first term. -/
example : cyclotomic 2 (ZMod 2) ∣ factorialPoly (ZMod 2) 1 := by
  simpa only [cyclotomic_two, factorialPoly_one, CharTwo.sub_eq_add, add_comm] using
    (dvd_rfl : (X + 1 : (ZMod 2)[X]) ∣ X + 1)

/-- The Taylor expansion of `F` at `1` begins `1 - X`. -/
example :
    PowerSeries.coeff 0
        (taylorAt (S := {n | 0 < n}) (n := 1) (by simp) (1 : ℤ) (by simp) (kontsevich ℤ)) = 1 ∧
      PowerSeries.coeff 1
        (taylorAt (S := {n | 0 < n}) (n := 1) (by simp) (1 : ℤ) (by simp) (kontsevich ℤ)) = -1 := by
  rw [kontsevich_def, coeff_taylorAt_factorialSeries_of_le _ _ _ _ (N := 2) (by norm_num),
    coeff_taylorAt_factorialSeries_of_le _ _ _ _ (N := 2) le_rfl]
  simp [sum_range_succ]

/-- The Taylor expansion of `F` at `1` continues `2 X ^ 2 - 5 X ^ 3 + 15 X ^ 4`: its coefficients
in degrees `2` through `4` agree with the corresponding signed Fishburn numbers. The terms `P_m`
with `m ≤ 4` give the first five, and `P_0 + ⋯ + P_4` is
`1 - X + 2 X ^ 2 - 5 X ^ 3 + 15 X ^ 4 + X ^ 5 Q` at `q = X + 1`, with
`Q = X ^ 5 + 9 X ^ 4 + 35 X ^ 3 + 76 X ^ 2 + 97 X + 67`. -/
example :
    PowerSeries.coeff 2
        (taylorAt (S := {n | 0 < n}) (n := 1) (by simp) (1 : ℤ) (by simp) (kontsevich ℤ)) = 2 ∧
      PowerSeries.coeff 3
        (taylorAt (S := {n | 0 < n}) (n := 1) (by simp) (1 : ℤ) (by simp) (kontsevich ℤ)) = -5 ∧
      PowerSeries.coeff 4
        (taylorAt (S := {n | 0 < n}) (n := 1) (by simp) (1 : ℤ) (by simp) (kontsevich ℤ)) = 15 := by
  have hT : taylor 1 (∑ m ∈ range 5, 1 * factorialPoly ℤ m) =
      1 - X + 2 * X ^ 2 - 5 * X ^ 3 + 15 * X ^ 4 +
        X ^ 5 * (X ^ 5 + 9 * X ^ 4 + 35 * X ^ 3 + 76 * X ^ 2 + 97 * X + 67) := by
    simp only [sum_range_succ, sum_range_zero, factorialPoly_succ, factorialPoly_zero, one_mul,
      zero_add, map_add, map_sub, taylor_mul, taylor_one, taylor_X_pow, C_1]
    ring
  rw [coeff_taylorAt_kontsevich_eq_taylor (by simp) 1 (by simp) (N := 5) (by norm_num),
    coeff_taylorAt_kontsevich_eq_taylor (by simp) 1 (by simp) (N := 5) (by norm_num),
    coeff_taylorAt_kontsevich_eq_taylor (by simp) 1 (by simp) (N := 5) (by norm_num), hT]
  simp [coeff_X, coeff_one, coeff_X_pow, coeff_X_pow_mul']

/-- The Taylor expansion of `F` at `-1` begins `3 + 11 X + 72 X ^ 2`. The truncation `∑_{n < 6} P_n`
gives all three coefficients. Taylor expansion at `-1` turns the factor `1 - q ^ i` of `P_n` into
`1 - (X - 1) ^ i`, and the coefficients below `X ^ 3` of the products come from those of the
factors. -/
example :
    PowerSeries.coeff 0
        (taylorAt (S := {n | 0 < n}) (n := 2) (by simp) (-1 : ℤ) (by simp) (kontsevich ℤ)) = 3 ∧
      PowerSeries.coeff 1
        (taylorAt (S := {n | 0 < n}) (n := 2) (by simp) (-1 : ℤ) (by simp) (kontsevich ℤ)) = 11 ∧
      PowerSeries.coeff 2
          (taylorAt (S := {n | 0 < n}) (n := 2) (by simp) (-1 : ℤ) (by simp) (kontsevich ℤ)) =
        72 := by
  have hc (i k : ℕ) : ((X + -1 : ℤ[X]) ^ i).coeff k = (-1) ^ (i - k) * (i.choose k : ℤ) := by
    simpa using coeff_X_add_C_pow (-1 : ℤ) i k
  rw [coeff_taylorAt_kontsevich_eq_taylor (by simp) (-1) (by simp) (N := 6) (by norm_num),
    coeff_taylorAt_kontsevich_eq_taylor (by simp) (-1) (by simp) (N := 6) (by norm_num),
    coeff_taylorAt_kontsevich_eq_taylor (by simp) (-1) (by simp) (N := 6) (by norm_num)]
  simp only [sum_range_succ, sum_range_zero, factorialPoly_succ, factorialPoly_zero, one_mul,
    zero_add, map_add, taylor_mul, taylor_one, map_sub, taylor_X_pow, coeff_add]
  refine ⟨?_, ?_, ?_⟩ <;> simp [coeff_mul, Finset.Nat.antidiagonal_succ, hc, coeff_one, coeff_X]

end TauCeti.Examples
