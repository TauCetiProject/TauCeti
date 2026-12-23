/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith

/-!
# Truncated gaps of an antitone sequence

For an antitone sequence `T : ℕ → ℤ` and a floor `b`, the gaps `T i - max (T (i + 1)) b - 1`,
counted when they are positive, add up to at most `T 0 - b`
(`Antitone.sum_toNat_sub_max_succ_le`): the sums `max (T i) b` telescope, and each gap is at most
one step of them.
-/

public section

namespace Antitone

/-- For an antitone sequence `T` of integers and a floor `b`, the gaps `T i - max (T (i + 1)) b - 1`
(counted when positive) add up to at most `T 0 - b`. -/
theorem sum_toNat_sub_max_succ_le {T : ℕ → ℤ} (hT : Antitone T) (b : ℤ) (K : ℕ) :
    ∑ i ∈ Finset.range K, (T i - max (T (i + 1)) b - 1).toNat ≤ (T 0 - b).toNat := by
  have key : ∀ K, ∑ i ∈ Finset.range K, (T i - max (T (i + 1)) b - 1).toNat +
      (max (T K) b - b).toNat ≤ (T 0 - b).toNat := by
    intro K
    induction K with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add]
      omega
    | succ K ih =>
      rw [Finset.sum_range_succ]
      have : T (K + 1) ≤ T K := hT (Nat.le_succ K)
      omega
  exact (Nat.le_add_right _ _).trans (key K)

end Antitone

