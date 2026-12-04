/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Parameters
import TauCeti.Combinatorics.Additive.ModularBehrend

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

/-- The tower factor `3 * l₀ s` and the digit loss `n * 2 ^ n` together cost at most
`W ^ 3` when the digit base raised to dimension `n` is at most `W`. -/
theorem sparse_place_cardinality_factor_le {s n : ℕ} {W : ℝ}
    (hbase : (2 * (l₀ s : ℝ)) ^ n ≤ W) : (3 * l₀ s * n * 2 ^ n : ℝ) ≤ W ^ 3 := by
  obtain rfl | hn := eq_or_ne n 0
  · simp only [pow_zero] at hbase
    simpa using pow_nonneg (zero_le_one.trans hbase) 3
  have hL : (3 : ℝ) ≤ l₀ s := by
    rw [l₀_def, Nat.cast_pow, Nat.cast_ofNat]
    exact le_self_pow₀ (by norm_num) (by omega)
  have hLW : (2 : ℝ) * l₀ s ≤ W := (le_self_pow₀ (by linarith) hn).trans hbase
  have hC : (3 : ℝ) * l₀ s ≤ W ^ 2 := calc
    (3 : ℝ) * l₀ s ≤ (2 * l₀ s) ^ 2 := by nlinarith
    _ ≤ W ^ 2 := by gcongr
  have hN : (n : ℝ) * 2 ^ n ≤ W := calc
    (n : ℝ) * 2 ^ n ≤ 2 ^ n * 2 ^ n := by gcongr; exact_mod_cast n.lt_two_pow_self.le
    _ = 4 ^ n := by rw [← mul_pow]; norm_num
    _ ≤ W := (pow_le_pow_left₀ (by norm_num) (by linarith) n).trans hbase
  rw [mul_assoc (3 * (l₀ s : ℝ)), pow_succ W 2]
  gcongr

-- The budget for the base pays both for rounding the digits and for the loss from the sphere.
private theorem towerDeg_le_sparse_bound {s n H : ℕ} {W : ℝ} (hn : 0 < n)
    (hbase : (2 * (l₀ s : ℝ)) ^ n ≤ W) (hHW : (H : ℝ) ≤ W)
    (hcover : (2 : ℝ) ^ s ≤ W * (2 * H) ^ n) :
    (towerDeg s : ℝ) ≤ ((H : ℝ) ^ n / (n * H ^ 2)) * W ^ 6 := by
  have hH : 0 < H := by
    by_contra! h
    have hz : (0 : ℝ) < 2 ^ s := by positivity
    simp [Nat.eq_zero_of_le_zero h, hn.ne', hz.not_ge] at hcover
  have hsize := sparse_place_cardinality_factor_le hbase
  have hW : 0 ≤ W := (Nat.cast_nonneg H).trans hHW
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
  have hbase' : ((2 * l₀ s : ℕ) : ℝ) ^ n ≤ W := by exact_mod_cast hbase
  have hW : 1 ≤ W := by
    refine le_trans ?_ hbase'
    have hpos : 0 < l₀ s := by rw [l₀_def]; positivity
    apply one_le_pow₀
    norm_cast
    omega
  have ho' : ((2 ^ s : ℕ) : ℝ) ≤ W ^ (n + 1) := by exact_mod_cast ho
  obtain ⟨H, hH, hfit, hHW, hcover, hdyadic⟩ :=
    exists_dyadic_digit_bound hn hW hmod ho' hbase'
  have hcover' : (2 : ℝ) ^ s ≤ W * (2 * H) ^ n := by exact_mod_cast hcover.le
  exact ⟨H, hH, hfit, towerDeg_le_sparse_bound hn hbase hHW hcover', hdyadic⟩

end TauCeti.OneSidedBound
