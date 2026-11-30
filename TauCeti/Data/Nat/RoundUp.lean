/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Tactic.Common

/-!
# Rounding a natural number up to a multiple

* `Nat.exists_dvd_between_of_pos`: rounding `M` up to a multiple of a positive `q` overshoots by
  less than `q`.
* `Nat.ceilDiv_eq_iff`: characterization of `n ⌈/⌉ r = b` for `0 < r` and `0 < n`.
* `Nat.ceilDiv_mul_sub_lt`: `(n ⌈/⌉ r) * r - n < r` for `0 < r`.
-/

public section

namespace Nat

/-- Rounding `M` up to a multiple of `q` overshoots by less than `q`. -/
theorem exists_dvd_between_of_pos {q : ℕ} (hq : 0 < q) (M : ℕ) :
    ∃ m, q ∣ m ∧ M ≤ m ∧ m < M + q := by
  refine ⟨q * ((M + q - 1) / q), ⟨_, rfl⟩, ?_, ?_⟩
  · have hrem := Nat.mod_lt (M + q - 1) hq
    have hdiv := Nat.mod_add_div (M + q - 1) q
    omega
  · have := Nat.mul_div_le (M + q - 1) q
    omega

/-- Characterization of ceiling division `n ⌈/⌉ r = b` for positive `r` and `n`. -/
theorem ceilDiv_eq_iff {n r b : ℕ} (hr : 0 < r) (hn : 0 < n) :
    n ⌈/⌉ r = b ↔ (b - 1) * r < n ∧ n ≤ b * r := by
  rcases b with _ | b
  · constructor
    · intro h
      have hle : n ⌈/⌉ r ≤ 0 := h.le
      rw [ceilDiv_le_iff_le_mul hr, mul_zero] at hle
      omega
    · rintro ⟨_, h⟩
      omega
  · rw [Nat.add_sub_cancel, Nat.eq_iff_le_and_ge, ceilDiv_le_iff_le_mul hr,
      ← Nat.lt_iff_add_one_le, ← not_le, ceilDiv_le_iff_le_mul hr, not_le,
      mul_comm r b, mul_comm r (b + 1), and_comm]

/-- Multiplying the ceiling quotient `n ⌈/⌉ r` by `r` overshoots `n` by less than `r`. -/
theorem ceilDiv_mul_sub_lt {n r : ℕ} (hr : 0 < r) : (n ⌈/⌉ r) * r - n < r := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hr
  · have hpos : 1 ≤ n ⌈/⌉ r := by
      by_contra! hle
      have h0 : n ⌈/⌉ r ≤ 0 := by omega
      rw [ceilDiv_le_iff_le_mul hr, mul_zero] at h0
      omega
    have hlt : (n ⌈/⌉ r - 1) * r < n :=
      ((ceilDiv_eq_iff hr hn).mp rfl).1
    have hmul : (n ⌈/⌉ r - 1) * r + r = (n ⌈/⌉ r) * r := by
      rw [Nat.sub_one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left r hpos)]
    omega

end Nat
