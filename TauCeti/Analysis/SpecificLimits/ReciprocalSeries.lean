/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Reciprocal series of consecutive integers

The geometric series with ratio `(n + 2)⁻¹` starting at the exponent two sums to the difference
`(n + 1)⁻¹ - (n + 2)⁻¹` of consecutive reciprocals, and its finite partial sums on `2 ≤ k ≤ M` for
any base `p ≠ 1` are bounded by `1 / (p * (p - 1))`. Summing the consecutive-reciprocal differences
over `n` telescopes to a series with sum one, or one half once its first term is dropped; started
at an arbitrary real `a`, the differences `(n + a)⁻¹ - (n + a + 1)⁻¹` sum to `a⁻¹`.

## Main results

* `TauCeti.sum_Icc_inv_pow_le`: for `p ≠ 1`, the partial sum of `p ^ (-k)` on `2 ≤ k ≤ M` is at
  most `1 / (p * (p - 1))`.
* `TauCeti.hasSum_inv_add_two_pow_add_two`: the geometric series with ratio `(n + 2)⁻¹`, from the
  exponent two.
* `TauCeti.hasSum_inv_add_sub_inv_add_add_one`: for every real `a`, the reciprocal differences
  `(n + a)⁻¹ - (n + a + 1)⁻¹` sum to `a⁻¹`.
* `TauCeti.hasSum_inv_add_one_sub_inv_add_two`: the telescoping series of reciprocal differences.
* `TauCeti.hasSum_inv_add_two_sub_inv_add_three`: the same telescoping series started at `n = 1`,
  with sum `1 / 2`.
* `TauCeti.hasSum_one_div_four_mul_sq_sub_one`: the reciprocals of `4(n + 1)² - 1` sum to `1 / 2`.
* `TauCeti.hasSum_inv_add_one_sub_inv_add`: reciprocal differences separated by `m` sum to the
  first `m` positive reciprocals.
-/

public section

open Filter Finset Topology

namespace TauCeti

/-- For `p ≠ 1`, the higher-power reciprocals `p ^ (-k)` on `2 ≤ k ≤ M` sum to at most
`1 / (p * (p - 1))` (and to `0 = 1 / (0 * (0 - 1))` when `p = 0`). -/
theorem sum_Icc_inv_pow_le {p : ℕ} (hp : p ≠ 1) (M : ℕ) :
    ∑ k ∈ Icc 2 M, ((p : ℝ) ^ k)⁻¹ ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
  rw [← Ico_add_one_right_eq_Icc]
  simp_rw [← inv_pow]
  rcases eq_or_ne p 0 with rfl | hp0
  · exact (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)).trans_eq (by norm_num)
  have hp1 : (1 : ℝ) < p := mod_cast Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hp0, hp⟩
  refine (geom_sum_Ico_le_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)).trans_eq ?_
  have hp_sub : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hp1.ne'
  field_simp

/-- The geometric series with ratio `(n + 2)⁻¹` starting at the exponent two sums to the
difference of consecutive reciprocals `(n + 1)⁻¹ - (n + 2)⁻¹`. -/
theorem hasSum_inv_add_two_pow_add_two (n : ℕ) :
    HasSum (fun k : ℕ ↦ (((n : ℝ) + 2)⁻¹) ^ (k + 2))
      (((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹) := by
  have h := (hasSum_geometric_of_lt_one
    (by positivity : 0 ≤ ((n : ℝ) + 2)⁻¹) (by
      rw [inv_lt_one₀ (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith)).mul_right (((n : ℝ) + 2)⁻¹ ^ 2)
  simp only [pow_add] at ⊢
  convert h using 1
  field_simp
  ring_nf
  field_simp
  ring

/-- Reciprocal differences separated by a natural-number gap are nonnegative. -/
theorem inv_add_one_sub_inv_add_nonneg (m q : ℕ) :
    0 ≤ ((q : ℝ) + 1)⁻¹ - ((m : ℝ) + q + 1)⁻¹ := by
  rw [sub_nonneg]
  exact inv_anti₀ (by positivity) (by linarith [m.cast_nonneg (α := ℝ)])

/-- `∑_q (1/(q + 1) − 1/(m + q + 1)) = ∑_{j<m} 1/(j + 1)`, a telescoping series with nonnegative
terms. -/
theorem hasSum_inv_add_one_sub_inv_add (m : ℕ) :
    HasSum (fun q : ℕ => ((q : ℝ) + 1)⁻¹ - ((m : ℝ) + q + 1)⁻¹)
      (∑ j ∈ range m, ((j : ℝ) + 1)⁻¹) := by
  set f : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹ with hf
  have hterm (q : ℕ) : ((q : ℝ) + 1)⁻¹ - ((m : ℝ) + q + 1)⁻¹ = f q - f (m + q) := by
    simp only [hf]
    push_cast
    ring
  refine (hasSum_iff_tendsto_nat_of_nonneg (inv_add_one_sub_inv_add_nonneg m) _).mpr ?_
  simp_rw [hterm]
  have hpart (N : ℕ) : ∑ q ∈ range N, (f q - f (m + q)) =
      ∑ j ∈ range m, f j - ∑ j ∈ range m, f (N + j) := by
    have h := sum_range_add f N m
    rw [add_comm N m, sum_range_add] at h
    rw [sum_sub_distrib]
    linarith
  simp_rw [hpart]
  have hT : Tendsto (fun N => ∑ j ∈ range m, f (N + j)) atTop (𝓝 0) := by
    simpa only [hf, Function.comp_apply, Nat.cast_add, one_div, sum_const_zero] using
      tendsto_finsetSum (range m) fun j _ =>
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat j)
  simpa using tendsto_const_nhds.sub hT

/-- For every real `a`, the reciprocal differences `(n + a)⁻¹ - (n + a + 1)⁻¹` telescope to a
series with sum `a⁻¹`. If `a` is one of `0, -1, -2, …`, this holds with the convention
`0⁻¹ = 0`. -/
theorem hasSum_inv_add_sub_inv_add_add_one (a : ℝ) :
    HasSum (fun n : ℕ ↦ ((n : ℝ) + a)⁻¹ - ((n : ℝ) + a + 1)⁻¹) a⁻¹ := by
  set f : ℕ → ℝ := fun n ↦ ((n : ℝ) + a)⁻¹ with hf
  have hterm (n : ℕ) : ((n : ℝ) + a)⁻¹ - ((n : ℝ) + a + 1)⁻¹ = f n - f (n + 1) := by
    simp only [hf, Nat.cast_add, Nat.cast_one, add_right_comm]
  have hlim : Tendsto f atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop a tendsto_natCast_atTop_atTop)
  simp_rw [hterm]
  -- From an index `k > -a` on, the terms are nonnegative.
  obtain ⟨k, hk⟩ := exists_nat_gt (-a)
  refine (hasSum_nat_add_iff' k).mp ((hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ ?_) _).mpr ?_)
  · have hpos : 0 < ((n + k : ℕ) : ℝ) + a := by
      push_cast
      linarith [n.cast_nonneg (α := ℝ)]
    rw [← hterm, sub_nonneg]
    exact inv_anti₀ hpos (by linarith)
  · have hsum (N : ℕ) : ∑ n ∈ range N, (f (n + k) - f (n + k + 1)) = f k - f (N + k) := by
      simpa only [add_right_comm, zero_add] using sum_range_sub' (fun n ↦ f (n + k)) N
    have hf0 : f 0 = a⁻¹ := by simp [hf]
    simp_rw [hsum, sum_range_sub', hf0, sub_sub_cancel]
    simpa using tendsto_const_nhds.sub (hlim.comp (tendsto_add_atTop_nat k))

/-- The reciprocal differences `(n + 1)⁻¹ - (n + 2)⁻¹` telescope to a series with sum one. -/
theorem hasSum_inv_add_one_sub_inv_add_two :
    HasSum (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹) 1 := by
  simpa [add_assoc, one_add_one_eq_two] using hasSum_inv_add_sub_inv_add_add_one 1

/-- The reciprocal differences `(n + 2)⁻¹ - (n + 3)⁻¹` telescope to a series with sum `1 / 2`. -/
theorem hasSum_inv_add_two_sub_inv_add_three :
    HasSum (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹ - ((n : ℝ) + 3)⁻¹) (1 / 2) := by
  simpa [add_assoc, two_add_one_eq_three] using hasSum_inv_add_sub_inv_add_add_one 2

/-- The reciprocals of `4(n + 1)² - 1` sum to one half by telescoping over odd reciprocals. -/
theorem hasSum_one_div_four_mul_sq_sub_one :
    HasSum (fun n : ℕ ↦ 1 / (4 * (n + 1 : ℝ) ^ 2 - 1)) (1 / 2) := by
  let f (n : ℕ) : ℝ := (2 * n + 1)⁻¹
  have hfactor (n : ℕ) : 4 * (n + 1 : ℝ) ^ 2 - 1 = (2 * n + 1) * (2 * (n + 1) + 1) := by
    ring
  have hterm (n : ℕ) : 1 / (4 * (n + 1 : ℝ) ^ 2 - 1) = (f n - f (n + 1)) / 2 := by
    rw [hfactor]
    simp only [f, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ ?_) _).mpr ?_
  · rw [hfactor]
    positivity
  · simp_rw [hterm, ← sum_div, sum_range_sub']
    have hf : Tendsto f atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ 1
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
    simpa [f] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hf).div_const (2 : ℝ)

end TauCeti
