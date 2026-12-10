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
`F(1) = 1`, `F(-1) = 3` and `F(i) = 8 - 3i` at the complex roots of unity of orders one, two and
four. At every root `ζ` of `Φ_3`, for instance the universal root of `ℤ[q]/(Φ_3)`, it takes the
value `5 - ζ`. Each value is a sum over the first `n` terms at a root of `Φ_n`.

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

/-- `F(1) = 1`, `F(-1) = 3` and `F(i) = 8 - 3i`. -/
example :
    evalRoot (S := {n | 0 < n}) (n := 1) (by simp) (1 : ℂ) (by simp) (kontsevich ℤ) = 1 ∧
      evalRoot (S := {n | 0 < n}) (n := 2) (by simp) (-1 : ℂ) (by simp) (kontsevich ℤ) = 3 ∧
      evalRoot (S := {n | 0 < n}) (n := 4) (by simp) Complex.I
          (by simpa only [aeval_def] using
            Complex.isPrimitiveRoot_I.eval₂_cyclotomic (algebraMap ℤ ℂ))
          (kontsevich ℤ) = 8 - 3 * Complex.I := by
  simp only [kontsevich_def, evalRoot_factorialSeries]
  refine ⟨by simp, by norm_num [sum_range_succ, factorialPoly_succ], ?_⟩
  simp only [sum_range_succ, sum_range_zero, factorialPoly_succ, factorialPoly_zero, map_one,
    map_mul, map_sub, map_pow, aeval_X]
  linear_combination (-4 + 2 * Complex.I ^ 2 + Complex.I ^ 3 - Complex.I ^ 4) * Complex.I_sq

/-- `F(ζ) = 5 - ζ` at every root `ζ` of `Φ_3`, for instance at the universal root of
`ℤ[q]/(Φ_3)`. -/
example {B : Type*} [CommRing B] (ζ : B) (hζ : aeval ζ (cyclotomic 3 ℤ) = 0) :
    evalRoot (S := {n | 0 < n}) (n := 3) (by simp) ζ hζ (kontsevich ℤ) = 5 - ζ := by
  have h : ζ ^ 2 + ζ + 1 = 0 := by simpa [cyclotomic_three] using hζ
  rw [kontsevich_def, evalRoot_factorialSeries]
  simp only [sum_range_succ, sum_range_zero, factorialPoly_succ, factorialPoly_zero, map_one,
    map_mul, map_sub, map_pow, aeval_X]
  linear_combination (ζ - 2) * h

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
