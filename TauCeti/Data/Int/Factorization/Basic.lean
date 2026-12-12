/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.Ring

/-!
# Two-adic decomposition of integers

`Int.exists_eq_two_pow_mul_odd` writes a nonzero integer as `2 ^ k * m` with `m` odd, the integer
form of `Nat.exists_eq_two_pow_mul_odd`.
-/

public section

namespace Int

/-- A nonzero integer is a power of two times an odd integer. -/
theorem exists_eq_two_pow_mul_odd {n : ℤ} (hn : n ≠ 0) :
    ∃ k : ℕ, ∃ m : ℤ, Odd m ∧ n = 2 ^ k * m := by
  obtain ⟨k, m, hm, h⟩ := Nat.exists_eq_two_pow_mul_odd (natAbs_ne_zero.2 hn)
  have hm' : Odd (m : ℤ) := by exact_mod_cast hm
  rcases natAbs_eq n with h' | h'
  · exact ⟨k, m, hm', by rw [h', h]; push_cast; ring⟩
  · exact ⟨k, -m, hm'.neg, by rw [h', h]; push_cast; ring⟩

end Int
