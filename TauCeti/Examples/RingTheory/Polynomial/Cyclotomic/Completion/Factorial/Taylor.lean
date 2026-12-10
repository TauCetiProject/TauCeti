/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Factorial.Taylor
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Root values and Taylor coefficients of factorial series: reference values

Kontsevich's element `F = ∑_{n ≥ 0} P_n` of the full completion over `ℤ` takes the values
`F(1) = 1`, `F(-1) = 3` and `F(i) = 8 - 3i` at the complex roots of unity of orders one, two and
four. At every root `ζ` of `Φ_3`, for instance the universal root of `ℤ[q]/(Φ_3)`, it takes the
value `5 - ζ`. Each value is a sum over the first `n` terms at a root of `Φ_n`.

Its Taylor expansion at `1` begins `1 - X`, and at `-1` it begins `3 + 11 X + 72 X ^ 2`. The `k`th
coefficient at `-1` needs the terms `P_m` with `m < 2 (k + 1)`; the truncation at `6` gives all
three coefficients, beyond the bounds `2` and `4` of the first two.

Evaluation and the universal residue differ in a split algebra: over `ℂ`, where
`Φ_4 = (q - i)(q + i)`, the class of `q - i` in `ℂ[q]/(Φ_4)` is not zero, but its value at the root
`i` is.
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
          (by simpa [aeval_def, eval₂_eq_eval_map] using
            Complex.isPrimitiveRoot_I.isRoot_cyclotomic (by norm_num))
          (kontsevich ℤ) = 8 - 3 * Complex.I := by
  simp only [kontsevich_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [evalRoot_factorialSeries _ _ _ _ le_rfl]
    simp
  · rw [evalRoot_factorialSeries _ _ _ _ le_rfl]
    norm_num [sum_range_succ, factorialPoly_succ]
  · rw [evalRoot_factorialSeries _ _ _ _ le_rfl]
    simp only [sum_range_succ, sum_range_zero, factorialPoly_succ, factorialPoly_zero, map_one,
      map_mul, map_sub, map_pow, aeval_X]
    linear_combination (-4 + 2 * Complex.I ^ 2 + Complex.I ^ 3 - Complex.I ^ 4) * Complex.I_sq

/-- `F(ζ) = 5 - ζ` at every root `ζ` of `Φ_3`, for instance at the universal root of
`ℤ[q]/(Φ_3)`. -/
example {B : Type*} [CommRing B] (ζ : B) (hζ : aeval ζ (cyclotomic 3 ℤ) = 0) :
    evalRoot (S := {n | 0 < n}) (n := 3) (by simp) ζ hζ (kontsevich ℤ) = 5 - ζ := by
  have h : ζ ^ 2 + ζ + 1 = 0 := by simpa [cyclotomic_three] using hζ
  rw [kontsevich_def, evalRoot_factorialSeries _ _ _ _ le_rfl]
  simp only [sum_range_succ, sum_range_zero, factorialPoly_succ, factorialPoly_zero, map_one,
    map_mul, map_sub, map_pow, aeval_X]
  linear_combination (ζ - 2) * h

/-- Over `ℂ` the universal residue keeps the class of `q - i` modulo `Φ_4`, which is not zero,
while evaluation at the root `i` kills it. -/
example (S : Set ℕ) (h4 : 4 ∈ S) :
    evalRoot h4 (AdjoinRoot.root (cyclotomic 4 ℂ)) (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
        (fromPoly ℂ S (X - C Complex.I)) ≠ 0 ∧
      evalRoot h4 Complex.I
          (by simpa using Complex.isPrimitiveRoot_I.isRoot_cyclotomic (by norm_num))
          (fromPoly ℂ S (X - C Complex.I)) = 0 := by
  refine ⟨?_, by simp⟩
  rw [evalRoot_fromPoly, AdjoinRoot.aeval_eq, Ne, AdjoinRoot.mk_eq_zero]
  intro h
  have := natDegree_le_of_dvd h (X_sub_C_ne_zero Complex.I)
  rw [natDegree_cyclotomic, natDegree_X_sub_C] at this
  exact absurd this (by decide)

/-- The Taylor expansion of `F` at `1` begins `1 - X`. -/
example :
    PowerSeries.coeff 0
        (taylorAt (S := {n | 0 < n}) (n := 1) (by simp) (1 : ℤ) (by simp) (kontsevich ℤ)) = 1 ∧
      PowerSeries.coeff 1
        (taylorAt (S := {n | 0 < n}) (n := 1) (by simp) (1 : ℤ) (by simp) (kontsevich ℤ)) = -1 := by
  rw [kontsevich_def, coeff_taylorAt_factorialSeries _ _ _ _ (N := 2) (by norm_num),
    coeff_taylorAt_factorialSeries _ _ _ _ (N := 2) le_rfl]
  simp [sum_range_succ]

/-- The Taylor expansion of `F` at `-1` begins `3 + 11 X + 72 X ^ 2`. The truncation `∑_{n < 6} P_n`
gives all three coefficients. -/
example :
    PowerSeries.coeff 0
        (taylorAt (S := {n | 0 < n}) (n := 2) (by simp) (-1 : ℤ) (by simp) (kontsevich ℤ)) = 3 ∧
      PowerSeries.coeff 1
        (taylorAt (S := {n | 0 < n}) (n := 2) (by simp) (-1 : ℤ) (by simp) (kontsevich ℤ)) = 11 ∧
      PowerSeries.coeff 2
          (taylorAt (S := {n | 0 < n}) (n := 2) (by simp) (-1 : ℤ) (by simp) (kontsevich ℤ)) =
        72 := by
  have ht : taylor (-1) (∑ m ∈ range 6, 1 * factorialPoly ℤ m) =
      3 + 11 * X + 72 * X ^ 2 - 517 * X ^ 3 + 1709 * X ^ 4 - 3833 * X ^ 5 + 6397 * X ^ 6 -
        8206 * X ^ 7 + 8167 * X ^ 8 - 6294 * X ^ 9 + 3718 * X ^ 10 - 1651 * X ^ 11 +
        533 * X ^ 12 - 118 * X ^ 13 + 16 * X ^ 14 - X ^ 15 := by
    simp only [taylor_apply, sum_range_succ, sum_range_zero, factorialPoly_succ, factorialPoly_zero,
      one_mul, zero_add, add_comp, mul_comp, sub_comp, one_comp, pow_comp, X_comp, map_neg,
      map_one]
    ring
  have hc (k : ℕ) (hk : k < 3) :
      PowerSeries.coeff k
          (taylorAt (S := {n | 0 < n}) (n := 2) (by simp) (-1 : ℤ) (by simp) (kontsevich ℤ)) =
        (taylor (-1) (∑ m ∈ range 6, 1 * factorialPoly ℤ m)).coeff k := by
    rw [kontsevich_def, coeff_taylorAt_factorialSeries _ _ _ _ (N := 6) (by omega), taylor_coeff,
      coe_aeval_eq_eval]
  rw [hc 0 (by norm_num), hc 1 (by norm_num), hc 2 (by norm_num), ht]
  simp [coeff_X]

end TauCeti.Examples
