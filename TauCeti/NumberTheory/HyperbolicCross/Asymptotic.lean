/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HyperbolicCross.Basic

import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds
import TauCeti.NumberTheory.LSeries.HigherPole.DivisorSum

/-!
# The asymptotic size of the hyperbolic cross

For `d ≥ 1` the hyperbolic cross `Γ_d(N) = {k ∈ ℤᵈ : ∏ⱼ max(1, |kⱼ|) ≤ N}` satisfies
`#Γ_d(N) ∼ 2ᵈ / (d - 1)! · N (log N) ^ (d - 1)`. The count is a sum over the number `j ≤ d` of
nonzero coordinates; the vectors without zero coordinates give the leading term, and those with a
zero coordinate are fewer by a factor of order `log N` or more.

## Main results

* `TauCeti.tendsto_card_hyperbolicCross`: the limit of `#Γ_d(N) / (N (log N) ^ (d - 1))`.

## References

* D. Dung, V. Temlyakov and T. Ullrich, *Hyperbolic Cross Approximation*, Advanced Courses in
  Mathematics, CRM Barcelona, Birkhäuser, 2018, (2.3.2), p. 22, which gives the order of growth.
-/

public section

open Filter Finset
open scoped ArithmeticFunction.zeta Topology

namespace TauCeti

/-- The number of `j`-tuples of positive integers with product at most `N` is of smaller order than
`N (log N) ^ m` if `j ≤ m`. -/
private theorem tendsto_card_prod_le_div_of_le {j m : ℕ} (hjm : j ≤ m) :
    Tendsto (fun N : ℕ ↦
      (#{a ∈ Fintype.piFinset fun _ : Fin j ↦ Icc 1 N | ∏ i, a i ≤ N} : ℝ) /
        (N * Real.log N ^ m)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun N : ℕ ↦ Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpos (N : ℕ) : 0 ≤
      (#{a ∈ Fintype.piFinset fun _ : Fin j ↦ Icc 1 N | ∏ i, a i ≤ N} : ℝ) /
        (N * Real.log N ^ m) := by positivity
  rcases j with _ | j
  · -- There is at most one tuple of length zero.
    refine squeeze_zero' (.of_forall hpos) ?_ tendsto_one_div_atTop_nhds_zero_nat
    filter_upwards [hlog.eventually_ge_atTop 1, eventually_ge_atTop 1] with N hL hN
    have hcard : #{a ∈ Fintype.piFinset fun _ : Fin 0 ↦ Icc 1 N | ∏ i, a i ≤ N} ≤ 1 :=
      (card_filter_le _ _).trans (by simp)
    gcongr
    · exact_mod_cast hcard
    · exact le_mul_of_one_le_right (Nat.cast_nonneg N) (one_le_pow₀ hL)
  · refine squeeze_zero' (.of_forall hpos) ?_ (hlog.const_div_atTop ((2 : ℝ) ^ j))
    filter_upwards [hlog.eventually_ge_atTop 1, eventually_ge_atTop 1] with N hL hN
    have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
    have hcard := ArithmeticFunction.sum_Ioc_zeta_pow_le_mul_one_add_log_pow (j + 1) hN1
    rw [Nat.floor_natCast, ← Nat.cast_sum, Nat.add_sub_cancel,
      ← ArithmeticFunction.card_piFinset_Icc_filter_prod_le_eq_sum_zeta_pow] at hcard
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ ≤ N * (1 + Real.log N) ^ j * Real.log N := by gcongr
      _ ≤ N * (2 * Real.log N) ^ j * Real.log N := by gcongr; linarith
      _ = 2 ^ j * (N * Real.log N ^ (j + 1)) := by ring
      _ ≤ 2 ^ j * (N * Real.log N ^ m) := by gcongr

/-- **The asymptotic size of the hyperbolic cross**: for `d ≥ 1`,
`#Γ_d(N) / (N (log N) ^ (d - 1)) → 2ᵈ / (d - 1)!` as `N → ∞`. -/
theorem tendsto_card_hyperbolicCross {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun N : ℕ ↦ (#(hyperbolicCross d N) : ℝ) / (N * Real.log N ^ (d - 1))) atTop
      (𝓝 (2 ^ d / (d - 1).factorial)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [Nat.add_sub_cancel]
  -- The vectors without zero coordinates.
  have hmain : Tendsto (fun N : ℕ ↦
      (#{a ∈ Fintype.piFinset fun _ : Fin (m + 1) ↦ Icc 1 N | ∏ i, a i ≤ N} : ℝ) /
        (N * Real.log N ^ m)) atTop (𝓝 (m.factorial : ℝ)⁻¹) := by
    simpa only [Function.comp_def, Nat.floor_natCast, Nat.cast_sum,
      ArithmeticFunction.card_piFinset_Icc_filter_prod_le_eq_sum_zeta_pow] using
      (ArithmeticFunction.tendsto_sum_Ioc_zeta_pow_succ_div m).comp tendsto_natCast_atTop_atTop
  have hrest := tendsto_finsetSum (range (m + 1)) fun j hj ↦
    (tendsto_card_prod_le_div_of_le (Nat.lt_succ_iff.mp (mem_range.mp hj))).const_mul
      ((m + 1).choose j * 2 ^ j : ℝ)
  have h := hrest.add (hmain.const_mul ((2 : ℝ) ^ (m + 1)))
  simp only [mul_zero, sum_const_zero, zero_add, ← div_eq_mul_inv] at h
  refine h.congr fun N ↦ ?_
  rw [card_hyperbolicCross, sum_range_succ _ (m + 1), Nat.choose_self, one_mul]
  push_cast
  rw [add_div, sum_div]
  simp only [mul_div_assoc]

end TauCeti
