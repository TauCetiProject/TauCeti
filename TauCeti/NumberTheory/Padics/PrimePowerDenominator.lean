/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Analysis.Normed.Algebra.Ultra
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.NumberTheory.Padics.Basic

/-!
# Rational functions with denominator `1 - z ^ (d * p ^ m)`

Let `K` be a normed division algebra over `ℚ_[p]`. On the region `1 ≤ ‖z ^ d - 1‖` the denominator
`1 - z ^ (d * p ^ m)` has norm at least `1`, and it dominates every power of `z` up to its degree.
A quotient by it of a polynomial of smaller degree is therefore bounded by the norms of the
coefficients, uniformly in `z` and `m`. For `d = 1` the region is the complement of the residue disc
of `1`. These are the estimates behind the approximation of `p`-adic analytic functions by rational
functions whose coefficients are periodic modulo `p ^ m`.

## Main results

* `TauCeti.norm_pow_le_norm_one_sub_pow_mul_prime_pow`: `‖z ^ b‖ ≤ ‖1 - z ^ (d * p ^ m)‖` for
  `b ≤ d * p ^ m`.
* `TauCeti.norm_sum_div_one_sub_pow_mul_prime_pow_le`: the bound for quotients.
-/

public section

open Finset

namespace TauCeti

variable (p : ℕ) [hp : Fact p.Prime]

section Denominator

variable {K : Type*} [NormedDivisionRing K] [NormedAlgebra ℚ_[p] K] {z : K} {d : ℕ}

/-- On the region `1 ≤ ‖z ^ d - 1‖` the denominator `1 - z ^ (d * p ^ m)` dominates every power of
`z` up to its degree. -/
theorem norm_pow_le_norm_one_sub_pow_mul_prime_pow (hz : 1 ≤ ‖z ^ d - 1‖) (m : ℕ) {b : ℕ}
    (hb : b ≤ d * p ^ m) : ‖z ^ b‖ ≤ ‖1 - z ^ (d * p ^ m)‖ := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  have hpK : ‖(p : K)‖ < 1 := by
    rw [norm_natCast_p]
    exact inv_lt_one_of_one_lt₀ one_lt_natCast_p
  have hden : ‖1 - z ^ (d * p ^ m)‖ = ‖z ^ d - 1‖ ^ p ^ m := by
    rw [norm_sub_rev, pow_mul]
    simpa only [add_sub_cancel] using
      norm_one_add_pow_prime_pow_sub_one (fun x n _ ↦ norm_pow x n) hp.out hpK hz m
  rw [hden, norm_pow]
  obtain hz₁ | hz₁ := le_total ‖z‖ 1
  · exact (pow_le_one₀ (norm_nonneg _) hz₁).trans (one_le_pow₀ hz)
  · have hzd : ‖z‖ ^ d ≤ ‖z ^ d - 1‖ := by
      have h := IsUltrametricDist.norm_add_le_max (z ^ d - 1) 1
      rwa [sub_add_cancel, norm_one, max_eq_left hz, norm_pow] at h
    calc ‖z‖ ^ b ≤ ‖z‖ ^ (d * p ^ m) := pow_le_pow_right₀ hz₁ hb
      _ = (‖z‖ ^ d) ^ p ^ m := pow_mul _ _ _
      _ ≤ _ := by gcongr

/-- On the region `1 ≤ ‖z ^ d - 1‖` the denominator `1 - z ^ (d * p ^ m)` has norm at least `1`. -/
theorem one_le_norm_one_sub_pow_mul_prime_pow (hz : 1 ≤ ‖z ^ d - 1‖) (m : ℕ) :
    1 ≤ ‖1 - z ^ (d * p ^ m)‖ := by
  simpa using norm_pow_le_norm_one_sub_pow_mul_prime_pow p hz m (Nat.zero_le _)

/-- On the region `1 ≤ ‖z ^ d - 1‖` the denominator `1 - z ^ (d * p ^ m)` does not vanish. -/
theorem one_sub_pow_mul_prime_pow_ne_zero (hz : 1 ≤ ‖z ^ d - 1‖) (m : ℕ) :
    1 - z ^ (d * p ^ m) ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le (one_le_norm_one_sub_pow_mul_prime_pow p hz m))

/-- On the region `1 ≤ ‖z ^ d - 1‖`, a quotient by `1 - z ^ (d * p ^ m)` of a polynomial of smaller
degree with coefficients of norm at most `C` has norm at most `C`. -/
theorem norm_sum_div_one_sub_pow_mul_prime_pow_le (hz : 1 ≤ ‖z ^ d - 1‖) (m : ℕ) {a : ℕ → K}
    {C : ℝ} (hC : 0 ≤ C) (ha : ∀ b < d * p ^ m, ‖a b‖ ≤ C) :
    ‖(∑ b ∈ range (d * p ^ m), a b * z ^ b) / (1 - z ^ (d * p ^ m))‖ ≤ C := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (one_sub_pow_mul_prime_pow_ne_zero p hz m))]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun b hb ↦ ?_
  rw [norm_mul]
  exact mul_le_mul (ha b (mem_range.mp hb))
    (norm_pow_le_norm_one_sub_pow_mul_prime_pow p hz m (mem_range.mp hb).le) (norm_nonneg _) hC

end Denominator

end TauCeti
