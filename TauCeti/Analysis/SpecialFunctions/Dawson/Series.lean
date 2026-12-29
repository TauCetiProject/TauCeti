/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Dawson.Basic
import TauCeti.Analysis.SpecialFunctions.Erf.Series
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Maclaurin expansion of Dawson's integral

Dawson's integral occurs in Weber's function `V(-1/2, z)` (DLMF 12.7.4). The expansion
at zero fixes its normalization and the sign of its first correction, `F(z) = z − 2z³/3 + O(z⁵)`.

The identity `TauCeti.dawson_eq_erf_I_mul` (DLMF 7.5.1) turns the series of
`exp(z²) erf z` from `TauCeti.Complex.hasSum_exp_sq_mul_erf` (DLMF 7.6.2) into an odd
series with alternating coefficients. As for `TauCeti.sinIntegral_sub_sum_isBigO_pow`,
the tail starting at index `N` is `O(z^(2N+1))` at zero.
-/

public section

open Complex Asymptotics
open scoped Nat Real Topology

namespace TauCeti

/-- The Maclaurin series of Dawson's integral converges for every complex argument. -/
theorem hasSum_dawson (z : ℂ) :
    HasSum (fun n : ℕ ↦ (-2) ^ n * z ^ (2 * n + 1) / (2 * n + 1)‼) (dawson z) := by
  have h := (Complex.hasSum_exp_sq_mul_erf (I * z)).mul_left (-I * (Real.sqrt π : ℂ) / 2)
  rw [mul_pow, I_sq, neg_one_mul, ← dawson_eq_erf_I_mul] at h
  refine h.congr_fun fun n ↦ ?_
  have hπ : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  rw [mul_pow I, pow_succ I, pow_mul I, I_sq, neg_pow]
  field_simp
  linear_combination z ^ (2 * n + 1) * I_sq

/-- Truncating the odd Maclaurin series of Dawson's integral before index `N` gives an
error of order `O(z^(2N+1))` at zero. -/
theorem dawson_sub_sum_isBigO_pow (N : ℕ) :
    (fun z ↦ dawson z - ∑ n ∈ Finset.range N, (-2) ^ n * z ^ (2 * n + 1) / (2 * n + 1)‼)
      =O[𝓝 0] fun z ↦ z ^ (2 * N + 1) := by
  refine isBigO_pow_of_hasSum_mul_pow_mul_add (m := 2)
    (c := fun n ↦ (-2 : ℂ) ^ (n + N) / (2 * (n + N) + 1)‼)
    (.of_forall fun z ↦ ((hasSum_nat_add_iff' N).2 (hasSum_dawson z)).congr_fun fun n ↦ ?_)
  rw [mul_add, add_assoc, div_mul_eq_mul_div]

/-- Dawson's integral satisfies `F(z) = z − 2z³/3 + O(z⁵)` as `z → 0`. -/
theorem dawson_sub_cubic_isBigO_pow :
    (fun z ↦ dawson z - (z - 2 * z ^ 3 / 3)) =O[𝓝 0] fun z ↦ z ^ 5 :=
  (dawson_sub_sum_isBigO_pow 2).congr_left fun z ↦ by
    norm_num [Finset.sum_range_succ, Nat.doubleFactorial]
    ring

end TauCeti
