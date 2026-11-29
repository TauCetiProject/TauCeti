/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.CardIntervalMod

/-!
# An upper bound for the integers of an interval with given residue

Mathlib's `Int.Ico_filter_modEq_card` counts the integers of `[a, b)` congruent to `v` modulo
`r > 0` exactly, as a difference of two ceilings. For estimates, the useful consequence is the
uniform bound `(b - a) / r + 1`, independent of the residue `v`: a box of side `L` in `ℤ^n`
contains at most `(L / r + 1) ^ n` points of any one residue class modulo `r`.

Through the injective affine map `x ↦ t - k x`, the same argument bounds the number of integers
`x` of `[a, b)` with `q ∣ t - k x` by `k (b - a) / q + 1` (`Int.card_Ico_filter_dvd_sub_mul_le`).
-/

public section

open Finset

namespace Int

/-- An interval `[a, b)` of integers with `a ≤ b` contains at most `(b - a) / r + 1` integers
congruent to `v` modulo `r > 0`, whatever the residue `v`. -/
theorem card_Ico_filter_modEq_le {r : ℤ} (hr : 0 < r) {a b : ℤ} (hab : a ≤ b) (v : ℤ) :
    (#{x ∈ Ico a b | x ≡ v [ZMOD r]} : ℚ) ≤ (b - a) / r + 1 := by
  have hr' : (0 : ℚ) < r := by exact_mod_cast hr
  have hcard : ((#{x ∈ Ico a b | x ≡ v [ZMOD r]} : ℤ) : ℚ) =
      ((max (⌈(b - v) / (r : ℚ)⌉ - ⌈(a - v) / (r : ℚ)⌉) 0 : ℤ) : ℚ) := by
    rw [Ico_filter_modEq_card _ _ hr]
  rw [Int.cast_natCast] at hcard
  rw [hcard, Int.cast_max, Int.cast_zero, max_le_iff]
  have hba : (0 : ℚ) ≤ (b - a) / r := div_nonneg (by exact_mod_cast sub_nonneg.mpr hab) hr'.le
  refine ⟨?_, by linarith⟩
  have h₁ := Int.ceil_lt_add_one ((b - v) / (r : ℚ))
  have h₂ := Int.le_ceil ((a - v) / (r : ℚ))
  have hsplit : ((b : ℚ) - a) / r = (b - v) / r - (a - v) / r := by ring
  push_cast
  linarith

/-- For `k > 0` and `q > 0`, an interval `[a, b)` of integers with `a ≤ b` contains at most
`k (b - a) / q + 1` integers `x` with `q ∣ t - k x`: the map `x ↦ t - k x` sends them injectively
to multiples of `q` in an interval with `k (b - a)` integers. -/
theorem card_Ico_filter_dvd_sub_mul_le (t : ℤ) {k q : ℤ} (hk : 0 < k) (hq : 0 < q) {a b : ℤ}
    (hab : a ≤ b) : (#{x ∈ Ico a b | q ∣ t - k * x} : ℚ) ≤ k * (b - a) / q + 1 := by
  have hinj : #{x ∈ Ico a b | q ∣ t - k * x} ≤
      #{v ∈ Ico (t - k * b + 1) (t - k * a + 1) | v ≡ 0 [ZMOD q]} := by
    refine card_le_card_of_injOn (fun x ↦ t - k * x) (fun x hx ↦ ?_) fun x _ x' _ h ↦ ?_
    · simp only [coe_filter, mem_Ico, Set.mem_ofPred_eq] at hx
      simp only [coe_filter, mem_Ico, Set.mem_ofPred_eq, Int.modEq_zero_iff_dvd]
      obtain ⟨⟨hx₁, hx₂⟩, hd⟩ := hx
      have h₁ : k * a ≤ k * x := mul_le_mul_of_nonneg_left hx₁ hk.le
      have h₂ : k * x ≤ k * (b - 1) := mul_le_mul_of_nonneg_left (by omega) hk.le
      exact ⟨⟨by linarith, by linarith⟩, hd⟩
    · simp only at h
      exact mul_left_cancel₀ hk.ne' (by linarith)
  have hab' : t - k * b + 1 ≤ t - k * a + 1 := by
    linarith [mul_le_mul_of_nonneg_left hab hk.le]
  calc (#{x ∈ Ico a b | q ∣ t - k * x} : ℚ)
      ≤ #{v ∈ Ico (t - k * b + 1) (t - k * a + 1) | v ≡ 0 [ZMOD q]} := by exact_mod_cast hinj
    _ ≤ ((t - k * a + 1 : ℤ) - (t - k * b + 1 : ℤ)) / q + 1 := card_Ico_filter_modEq_le hq hab' 0
    _ = k * (b - a) / q + 1 := by push_cast; ring

end Int
