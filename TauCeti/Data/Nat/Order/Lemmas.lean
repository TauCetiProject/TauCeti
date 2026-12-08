/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Basic

/-!
# Order lemmas about the natural numbers

A predicate on `ℕ` that fails at `0` and holds at `n` switches on at some `k < n`: `P k` fails
and `P (k + 1)` holds (`Nat.exists_lt_not_and_succ`). This is the bounded form of Mathlib's
`Nat.exists_not_and_succ_of_not_zero_of_exists`, and locates the interval `[p k, p (k + 1))` of a
partition `p` where a threshold is crossed.
-/

public section

namespace Nat

/-- A predicate that fails at `0` and holds at `n` switches on at some `k < n`: `P k` fails and
`P (k + 1)` holds. -/
theorem exists_lt_not_and_succ {P : ℕ → Prop} {n : ℕ} (h0 : ¬P 0) (hn : P n) :
    ∃ k < n, ¬P k ∧ P (k + 1) := by
  induction n with
  | zero => exact absurd hn h0
  | succ n ih =>
    by_cases hPn : P n
    · obtain ⟨k, hk, hk'⟩ := ih hPn
      exact ⟨k, Nat.lt_trans hk (Nat.lt_add_one n), hk'⟩
    · exact ⟨n, Nat.lt_add_one n, hPn, hn⟩

end Nat
