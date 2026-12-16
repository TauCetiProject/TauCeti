/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# A geometric bound on a sum of natural numbers

Read from right to left, the terms are bounded by `D / p`, `D / p²`, and so on.
For `p ≥ 2` their sum is bounded by `D` independently of the length of the sequence.
-/

public section

namespace TauCeti

/-- If `a j` is bounded by `D / p ^ (m - j)` for `j < m` and `2 ≤ p`,
the sum of the first `m` terms is at most `D`. -/
theorem sum_range_le_of_pow_mul_le {p m D : ℕ} (hp : 2 ≤ p) (a : ℕ → ℕ)
    (h : ∀ j < m, p ^ (m - j) * a j ≤ D) :
    ∑ j ∈ Finset.range m, a j ≤ D := by
  induction m generalizing D with
  | zero => simp
  | succ m ih =>
    have h' (j : ℕ) (hj : j ≤ m) : p ^ (m - j) * a j ≤ D / 2 := by
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
      calc
        _ ≤ p ^ (m - j) * a j * p := Nat.mul_le_mul_left _ hp
        _ = p ^ (m + 1 - j) * a j := by
          rw [Nat.succ_sub hj, Nat.pow_succ, Nat.mul_right_comm]
        _ ≤ D := h j (Nat.lt_succ_of_le hj)
    have hlast : a m ≤ D / 2 := by simpa using h' m le_rfl
    have hfirst := ih (D := D / 2) (fun j hj ↦ h' j hj.le)
    rw [Finset.sum_range_succ]
    omega

end TauCeti
