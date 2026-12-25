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
`F(1) = 1` and `F(-1) = 3` in every ring (`TauCeti.CycloCompletion.evalRoot_one_kontsevich` and
`TauCeti.CycloCompletion.evalRoot_neg_one_kontsevich`). At every root `ζ` of `Φ_3` in any ring, for
instance the universal root of `ℤ[q]/(Φ_3)`, it takes the value `5 - ζ`
(`TauCeti.CycloCompletion.evalRoot_kontsevich_of_cyclotomic_three`). Likewise `F(ζ) = 8 - 3ζ` at
every root of `Φ_4`, for instance `F(i) = 8 - 3i` at the complex root `i`, `F(ζ) = 9 - 5ζ - 3ζ²`
at every root of `Φ_5` and `F(ζ) = 17 - 13ζ` at every root of `Φ_6`
(`TauCeti.CycloCompletion.evalRoot_kontsevich_of_cyclotomic_four`,
`evalRoot_kontsevich_of_cyclotomic_five` and `evalRoot_kontsevich_of_cyclotomic_six`). Each value
is a sum over the first `n` terms at a root of `Φ_n`.

Its Taylor expansion at `1` begins `1 - X + 2 X ^ 2 - 5 X ^ 3 + 15 X ^ 4`, with the Fishburn numbers
`1, 1, 2, 5, 15` up to sign as coefficients
(`TauCeti.CycloCompletion.trunc_taylorAt_one_kontsevich`; the coefficients in degrees `2` through
`4` are `TauCeti.CycloCompletion.coeff_two_taylorAt_one_kontsevich` and its two siblings), and at
`-1` it begins `3 + 11 X + 72 X ^ 2`. Summing the terms `P_m` with `m ≤ k` suffices to compute the
`k`th coefficient at `1`. Summing the terms `P_m` with `m < 2 (k + 1)` suffices to compute the `k`th
coefficient at `-1`. The truncation at `6` gives all three coefficients, beyond the bounds `2` and
`4` of the first two; the check computes them modulo `X ^ 3`. In characteristic two a shorter
truncation can suffice, as `Φ_2 = q + 1` divides `P_1 = 1 - q` over `𝔽_2`.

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

/-- `F(1) = 1`, `F(-1) = 3` and `F(i) = 8 - 3i`, the last at the complex root `i` of `Φ_4`. -/
example :
    evalRoot (S := {n | 0 < n}) (n := 1) (by simp) (1 : ℂ) (by simp) (kontsevich ℤ) = 1 ∧
      evalRoot (S := {n | 0 < n}) (n := 2) (by simp) (-1 : ℂ) (by simp) (kontsevich ℤ) = 3 ∧
      evalRoot (S := {n | 0 < n}) (n := 4) (by simp) Complex.I
          Complex.isPrimitiveRoot_I.aeval_cyclotomic (kontsevich ℤ) = 8 - 3 * Complex.I :=
  ⟨evalRoot_one_kontsevich, evalRoot_neg_one_kontsevich,
    evalRoot_kontsevich_of_cyclotomic_four _ _⟩

/-- In characteristic two the cutoff `n ≤ N` is not needed: `Φ_2 = q + 1` divides `P_1 = 1 - q`
over `𝔽_2`, so the value of a factorial series at a root of `Φ_2` is its first term. -/
example : cyclotomic 2 (ZMod 2) ∣ factorialPoly (ZMod 2) 1 := by
  simpa only [cyclotomic_two, factorialPoly_one, CharTwo.sub_eq_add, add_comm] using
    (dvd_rfl : (X + 1 : (ZMod 2)[X]) ∣ X + 1)

/-- The Taylor expansion of `F` at `1` begins `1 - X`: the first two coefficients of
`TauCeti.CycloCompletion.trunc_taylorAt_one_kontsevich`. -/
example :
    PowerSeries.coeff 0
        (taylorAt (S := {n | 0 < n}) (n := 1) (by simp) (1 : ℤ) (by simp) (kontsevich ℤ)) = 1 ∧
      PowerSeries.coeff 1
        (taylorAt (S := {n | 0 < n}) (n := 1) (by simp) (1 : ℤ) (by simp) (kontsevich ℤ)) = -1 := by
  have h := trunc_taylorAt_one_kontsevich (R := ℤ) (B := ℤ)
  exact ⟨by simpa [PowerSeries.coeff_trunc] using congrArg (fun p : ℤ[X] ↦ p.coeff 0) h,
    by simpa [PowerSeries.coeff_trunc, coeff_X, coeff_one] using
      congrArg (fun p : ℤ[X] ↦ p.coeff 1) h⟩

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
  -- The coefficients below `X ^ 3` are those of the truncation `∑_{n < 6} P_n`, shifted at `-1`.
  have h := trunc_taylorAt_factorialSeries_of_le (R := ℤ) (n := 2) (by simp) (-1 : ℤ) (by simp)
    (fun _ ↦ 1) (k := 3) (N := 6) (by norm_num)
  rw [← kontsevich_def, Algebra.algebraMap_self, Polynomial.map_id] at h
  have hF (k : ℕ) (hk : k < 3) :
      PowerSeries.coeff k
          (taylorAt (S := {n | 0 < n}) (n := 2) (by simp) (-1 : ℤ) (by simp) (kontsevich ℤ)) =
        (taylor (-1) (∑ m ∈ range 6, 1 * factorialPoly ℤ m)).coeff k := by
    simpa [PowerSeries.coeff_trunc, hk] using congrArg (fun p : ℤ[X] ↦ p.coeff k) h
  rw [hF 0 (by norm_num), hF 1 (by norm_num), hF 2 (by norm_num)]
  simp only [sum_range_succ, sum_range_zero, factorialPoly_succ, factorialPoly_zero, one_mul,
    zero_add, map_add, taylor_mul, taylor_one, map_sub, taylor_X_pow, coeff_add]
  refine ⟨?_, ?_, ?_⟩ <;> simp [coeff_mul, Finset.Nat.antidiagonal_succ, hc, coeff_one, coeff_X]

end TauCeti.Examples
