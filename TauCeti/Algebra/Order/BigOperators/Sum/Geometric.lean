/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Ring.GeomSum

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
  calc
    _ ≤ ∑ j ∈ Finset.range m, D / p ^ (m - j) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega : 0 < p))).mpr
      rw [Nat.mul_comm]
      exact h j (Finset.mem_range.mp hj)
    _ = ∑ i ∈ Finset.Ico 1 (m + 1), D / p ^ i := by
      rw [Finset.range_eq_Ico, Finset.sum_Ico_reflect (fun i ↦ D / p ^ i) 0 (Nat.le_succ m)]
      simp
    _ ≤ D / (p - 1) := Nat.geom_sum_Ico_le hp D (m + 1)
    _ ≤ D := Nat.div_le_self _ _

end TauCeti
