/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Tactic.Common

/-!
# Rounding a natural number up to a multiple

* `Nat.exists_dvd_between_of_pos`: rounding `M` up to a multiple of a positive `q` overshoots by
  less than `q`.
* `Nat.mul_sub_one_div`: the floor quotient just below a multiple of a positive divisor.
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

/-- For positive `n`, the floor quotient of `i * n - 1` by `n` is `i - 1`. -/
theorem mul_sub_one_div {n i : ℕ} (hn : 0 < n) : (i * n - 1) / n = i - 1 := by
  by_cases hi : i = 0
  · simp [hi]
  have hi' : 0 < i := Nat.pos_of_ne_zero hi
  have hs : i * n - 1 + 1 = i * n := Nat.sub_add_cancel (Nat.mul_pos hi' hn)
  have hdvd : n ∣ i * n - 1 + 1 := hs ▸ Nat.dvd_mul_left n i
  have hsucc := Nat.succ_div_of_dvd hdvd
  rw [hs, Nat.mul_div_cancel i hn] at hsucc
  omega

end Nat
