/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic

/-!
# Standard representatives of residues

Compute the representative of a difference in terms of those of its two operands, accounting
for wraparound at zero.
-/

public section

namespace ZMod

/-- The representative of subtraction wraps around exactly when the subtrahend's
representative is larger. -/
theorem val_sub_eq_ite {n : ℕ} [NeZero n] (a b : ZMod n) :
    (a - b).val = if b.val ≤ a.val then a.val - b.val else n + a.val - b.val := by
  split_ifs with h
  · exact val_sub h
  · have := val_lt a
    have := val_lt b
    have hv : n + a.val - b.val < n := by omega
    have he : n + a.val - b.val + b.val = n + a.val := by omega
    have hc : ((n + a.val - b.val : ℕ) : ZMod n) = a - b := by
      apply eq_sub_of_add_eq
      calc
        _ = ((n + a.val - b.val + b.val : ℕ) : ZMod n) := by simp
        _ = a := by rw [he, Nat.cast_add, natCast_self, zero_add, natCast_zmod_val]
    rw [← hc, val_natCast_of_lt hv]

end ZMod
