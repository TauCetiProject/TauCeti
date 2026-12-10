/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Factorial.Taylor

import TauCeti.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Root values and Taylor coefficients of factorial series: reference values

Kontsevich's element `F = ∑_{n ≥ 0} P_n` of the full completion over `ℤ` takes the values
`F(1) = 1` and `F(-1) = 3` in every ring (`TauCeti.Examples.evalRoot_one_kontsevich` and
`TauCeti.Examples.evalRoot_neg_one_kontsevich`, which the checks of power maps and reexpansion
use), and `F(i) = 8 - 3i` at the complex root of unity of order four. At every root `ζ` of `Φ_3`
in any ring, for instance the universal root of `ℤ[q]/(Φ_3)`, it takes the value `5 - ζ`. Each
value is a sum over the first `n` terms at a root of `Φ_n`.

Its Taylor expansion at `1` begins `1 - X`, and at `-1` it begins `3 + 11 X + 72 X ^ 2`. Summing the
terms `P_m` with `m < 2 (k + 1)` suffices to compute the `k`th coefficient at `-1`. The truncation
at `6` gives all three coefficients, beyond the bounds `2` and `4` of the first two; the check
computes them modulo `X ^ 3`.

Zagier tabulates these values at the roots of unity of orders one to four (§5). He gives the
expansions of `F(ζ (1 - x))` at `ζ = 1` (§2, (24)) and at `ζ = -1` (§5). At `-1` his `x` is our
`X = q + 1`; at `1` it is `-X`.

## References

* D. Zagier, *Vassiliev invariants and a strange identity related to the Dedekind eta-function*,
  Topology **40** (2001), 945–960, §§2 and 5.
-/

public section

open Finset Polynomial

namespace TauCeti.Examples

open CycloCompletion

/-- `F(1) = 1` at the root `1` of `Φ_1`, in every ring: the sum has the single term `P_0 = 1`. -/
theorem evalRoot_one_kontsevich {B : Type*} [Ring B] :
    evalRoot (S := {n | 0 < n}) (n := 1) (by simp) (1 : B) (by simp) (kontsevich ℤ) = 1 := by
  rw [kontsevich_def, evalRoot_factorialSeries]
  simp

/-- `F(-1) = 3` at the root `-1` of `Φ_2`, in every ring: `P_0 + P_1 = 1 + (1 - q)` at `q = -1`. -/
theorem evalRoot_neg_one_kontsevich {B : Type*} [Ring B] :
    evalRoot (S := {n | 0 < n}) (n := 2) (by simp) (-1 : B) (by simp) (kontsevich ℤ) = 3 := by
  rw [kontsevich_def, evalRoot_factorialSeries]
  norm_num [sum_range_succ, factorialPoly_succ]

/-- `F(1) = 1`, `F(-1) = 3` and `F(i) = 8 - 3i`. At `i`, where `i ^ 2 = -1` and `i ^ 3 = -i`, the
sum `P_0 + P_1 + P_2 + P_3` is `1 + (1 - i) + 2 (1 - i) + 2 (1 - i) (1 + i)`, and
`(1 - i) (1 + i) = 2`. -/
example :
    evalRoot (S := {n | 0 < n}) (n := 1) (by simp) (1 : ℂ) (by simp) (kontsevich ℤ) = 1 ∧
      evalRoot (S := {n | 0 < n}) (n := 2) (by simp) (-1 : ℂ) (by simp) (kontsevich ℤ) = 3 ∧
      evalRoot (S := {n | 0 < n}) (n := 4) (by simp) Complex.I
          Complex.isPrimitiveRoot_I.aeval_cyclotomic (kontsevich ℤ) = 8 - 3 * Complex.I := by
  refine ⟨evalRoot_one_kontsevich, evalRoot_neg_one_kontsevich, ?_⟩
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq, neg_one_mul]
  rw [kontsevich_def, evalRoot_factorialSeries]
  simp only [sum_range_succ, sum_range_zero, factorialPoly_succ, factorialPoly_zero, map_one,
    map_mul, map_sub, map_pow, aeval_X, zero_add, Nat.reduceAdd, pow_one, Complex.I_sq, hI3]
  linear_combination (-2 : ℂ) * Complex.I_sq

/-- `F(ζ) = 5 - ζ` at every root `ζ` of `Φ_3` in any ring, for instance at the universal root of
`ℤ[q]/(Φ_3)`: over `ℤ`, `P_0 + P_1 + P_2 = 5 - q + (q - 2) Φ_3`. -/
example {B : Type*} [Ring B] (ζ : B) (hζ : aeval ζ (cyclotomic 3 ℤ) = 0) :
    evalRoot (S := {n | 0 < n}) (n := 3) (by simp) ζ hζ (kontsevich ℤ) = 5 - ζ := by
  have h : ∑ m ∈ range 3, factorialPoly ℤ m = 5 - X + (X - 2) * cyclotomic 3 ℤ := by
    simp only [sum_range_succ, sum_range_zero, factorialPoly_succ, factorialPoly_zero,
      cyclotomic_three]
    ring
  rw [kontsevich_def, evalRoot_factorialSeries]
  simp only [map_one, one_mul]
  rw [← map_sum, h, map_add, map_mul, hζ, mul_zero, add_zero, map_sub, map_ofNat, aeval_X]

/-- The Taylor expansion of `F` at `1` begins `1 - X`. -/
example :
    PowerSeries.coeff 0
        (taylorAt (S := {n | 0 < n}) (n := 1) (by simp) (1 : ℤ) (by simp) (kontsevich ℤ)) = 1 ∧
      PowerSeries.coeff 1
        (taylorAt (S := {n | 0 < n}) (n := 1) (by simp) (1 : ℤ) (by simp) (kontsevich ℤ)) = -1 := by
  rw [kontsevich_def, coeff_taylorAt_factorialSeries_of_le _ _ _ _ (N := 2) (by norm_num),
    coeff_taylorAt_factorialSeries_of_le _ _ _ _ (N := 2) le_rfl]
  simp [sum_range_succ]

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
  have hF (k : ℕ) (hk : k < 3) :
      PowerSeries.coeff k
          (taylorAt (S := {n | 0 < n}) (n := 2) (by simp) (-1 : ℤ) (by simp) (kontsevich ℤ)) =
        (taylor (-1) (∑ m ∈ range 6, 1 * factorialPoly ℤ m)).coeff k := by
    rw [kontsevich_def, coeff_taylorAt_factorialSeries_of_le _ _ _ _ (N := 6) (by omega),
      taylor_coeff, coe_aeval_eq_eval]
  have hc (i k : ℕ) : ((X + -1 : ℤ[X]) ^ i).coeff k = (-1) ^ (i - k) * (i.choose k : ℤ) := by
    simpa using coeff_X_add_C_pow (-1 : ℤ) i k
  rw [hF 0 (by norm_num), hF 1 (by norm_num), hF 2 (by norm_num)]
  simp only [sum_range_succ, sum_range_zero, factorialPoly_succ, factorialPoly_zero, one_mul,
    zero_add, map_add, taylor_mul, taylor_one, map_sub, taylor_X_pow, coeff_add]
  refine ⟨?_, ?_, ?_⟩ <;> simp [coeff_mul, Finset.Nat.antidiagonal_succ, hc, coeff_one, coeff_X]

end TauCeti.Examples
