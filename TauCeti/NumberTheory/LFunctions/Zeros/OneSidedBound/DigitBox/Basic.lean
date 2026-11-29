/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Parameters

/-!
# Dyadic digit boxes for sparse places

Given the tower parameters from `Parameters`, `exists_sparse_place_digit_bound` chooses
a positive dyadic side `H` that fits modulo `2 ^ s`. Its sphere-count lower bound
covers `towerDeg s` after multiplication by `W ^ 6`.

The dyadic choice and cardinality budget follow `New.Parameters.exists_isSparse` in
`grh/src/New/Reduction/Data/Existence.lean` of lsernau/grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC) at
`72fead1`.
-/

public section

namespace TauCeti.OneSidedBound

-- For `W ≤ 2 ^ s`, Mathlib's `exists_nat_pow_near` with base `2 ^ n` gives
-- `H ^ n ≤ 2 ^ s / W < (2 * H) ^ n`. For larger `W`, the unit box suffices.
private theorem exists_sparse_digit_bound {s n : ℕ} {W : ℝ} (hn : 0 < n)
    (hmod : (2 * l₀ s) ^ n ≤ 2 ^ s) (ho : (2 : ℝ) ^ s ≤ W ^ (n + 1))
    (hbase : (2 * (l₀ s : ℝ)) ^ n ≤ W) :
    ∃ H : ℕ, 0 < H ∧ (2 * l₀ s * H) ^ n ≤ 2 ^ s ∧ (H : ℝ) ≤ W ∧
      (2 : ℝ) ^ s < W * (2 * H) ^ n ∧ ∃ k : ℕ, H = 2 ^ k := by
  by_cases hW : W ≤ (2 : ℝ) ^ s
  · have hW₀ : 0 < W := lt_of_lt_of_le (by rw [l₀_def]; positivity) hbase
    obtain ⟨k, hlo, hhi⟩ := exists_nat_pow_near ((one_le_div hW₀).mpr hW)
      (one_lt_pow₀ (one_lt_two : (1 : ℝ) < 2) hn.ne')
    rw [pow_right_comm] at hlo
    rw [pow_succ', pow_right_comm (2 : ℝ) n k, ← mul_pow, div_lt_iff₀ hW₀, mul_comm] at hhi
    let H : ℕ := 2 ^ k
    have hcast : (H : ℝ) = 2 ^ k := by simp only [H, Nat.cast_pow, Nat.cast_ofNat]
    have hpow : (H : ℝ) ^ n ≤ (2 : ℝ) ^ s / W := by rwa [hcast]
    refine ⟨H, Nat.two_pow_pos k, ?_, ?_, ?_, k, rfl⟩
    · have hfit : (2 * (l₀ s : ℝ) * H) ^ n ≤ (2 : ℝ) ^ s := by
        rw [mul_pow]
        exact (mul_le_mul hbase hpow (by positivity) hW₀.le).trans_eq
          (mul_div_cancel₀ _ hW₀.ne')
      exact_mod_cast hfit
    · apply le_of_pow_le_pow_left₀ hn.ne' hW₀.le
      rw [le_div_iff₀ hW₀] at hpow
      exact le_of_mul_le_mul_right (hpow.trans (by simpa only [pow_succ] using ho)) hW₀
    · rwa [hcast]
  · have hW₁ : 1 ≤ W := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans (lt_of_not_ge hW).le
    refine ⟨1, Nat.one_pos, by simpa only [mul_one] using hmod, by exact_mod_cast hW₁, ?_, 0, rfl⟩
    simp only [Nat.cast_one, mul_one]
    exact (lt_of_not_ge hW).trans_le (le_mul_of_one_le_right (zero_le_one.trans hW₁)
      (one_le_pow₀ (by norm_num)))

-- The budget for the base pays both for rounding the digits and for the loss from the sphere.
private theorem towerDeg_le_sparse_bound {s n H : ℕ} {W : ℝ} (hn : 0 < n)
    (hbase : (2 * (l₀ s : ℝ)) ^ n ≤ W) (hHW : (H : ℝ) ≤ W)
    (hcover : (2 : ℝ) ^ s ≤ W * (2 * H) ^ n) :
    (towerDeg s : ℝ) ≤ ((H : ℝ) ^ n / (n * H ^ 2)) * W ^ 6 := by
  have hH : 0 < H := by
    by_contra! h
    have hz : (0 : ℝ) < 2 ^ s := by positivity
    simp [Nat.eq_zero_of_le_zero h, hn.ne', hz.not_ge] at hcover
  have hW : 0 ≤ W := (Nat.cast_nonneg H).trans hHW
  have hL : (3 : ℝ) ≤ l₀ s := by
    rw [l₀_def, Nat.cast_pow, Nat.cast_ofNat]
    exact le_self_pow₀ (by norm_num) (by omega)
  have hLW : (2 : ℝ) * l₀ s ≤ W := (le_self_pow₀ (by linarith) hn.ne').trans hbase
  have hC : (3 : ℝ) * l₀ s ≤ W ^ 2 := calc
    (3 : ℝ) * l₀ s ≤ (2 * l₀ s) ^ 2 := by nlinarith
    _ ≤ W ^ 2 := by gcongr
  have hN : (n : ℝ) * 2 ^ n ≤ W := calc
    (n : ℝ) * 2 ^ n ≤ 2 ^ n * 2 ^ n := by gcongr; exact_mod_cast n.lt_two_pow_self.le
    _ = 4 ^ n := by rw [← mul_pow]; norm_num
    _ ≤ W := (pow_le_pow_left₀ (by norm_num) (by linarith) n).trans hbase
  have hsize : (3 * l₀ s * n * 2 ^ n : ℝ) ≤ W ^ 3 := by
    rw [mul_assoc (3 * (l₀ s : ℝ)), pow_succ W 2]
    exact mul_le_mul hC hN (by positivity) (by positivity)
  have hH₂ : (H : ℝ) ^ 2 ≤ W ^ 2 := by gcongr
  rw [towerDeg_def]
  push_cast
  calc
    3 * (l₀ s : ℝ) * 2 ^ s ≤ 3 * l₀ s * (W * (2 * H) ^ n) := by gcongr
    _ = (3 * l₀ s * n * 2 ^ n) * (W * ((H : ℝ) ^ n / (n : ℝ))) := by
      rw [mul_pow]
      field_simp
    _ ≤ W ^ 3 * (W * ((H : ℝ) ^ n / (n : ℝ))) := by gcongr
    _ = ((H : ℝ) ^ n / (n * H ^ 2)) * (W ^ 4 * H ^ 2) := by field_simp
    _ ≤ ((H : ℝ) ^ n / (n * H ^ 2)) * W ^ 6 := by
      have hWW : W ^ 4 * W ^ 2 = W ^ 6 := (pow_add W 4 2).symm
      rw [← hWW]
      gcongr

/-- For a positive dimension `n` and a scale `W` satisfying the base, overlap, and
modulus bounds, choose a side length `H = 2 ^ k` for the modular Behrend construction.
The digit box fits modulo `2 ^ s`, and its sphere-count lower bound covers the tower
degree after multiplication by `W ^ 6`. -/
theorem exists_sparse_place_digit_bound {s n : ℕ} {W : ℝ} (hn : 0 < n)
    (hmod : (2 * l₀ s) ^ n ≤ 2 ^ s) (ho : (2 : ℝ) ^ s ≤ W ^ (n + 1))
    (hbase : (2 * (l₀ s : ℝ)) ^ n ≤ W) :
    ∃ H : ℕ, 0 < H ∧ (2 * l₀ s * H) ^ n ≤ 2 ^ s ∧
      (towerDeg s : ℝ) ≤ ((H : ℝ) ^ n / (n * H ^ 2)) * W ^ 6 ∧ ∃ k : ℕ, H = 2 ^ k := by
  obtain ⟨H, hH, hfit, hHW, hcover, hdyadic⟩ := exists_sparse_digit_bound hn hmod ho hbase
  exact ⟨H, hH, hfit, towerDeg_le_sparse_bound hn hbase hHW hcover.le, hdyadic⟩

end TauCeti.OneSidedBound
