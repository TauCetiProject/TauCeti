/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Data.Nat.Choose.Ratio
import TauCeti.Data.Nat.Factorial.Basic

/-!
# Drawing with and without replacement in an ordered field

For `j ≤ n`, the ratio `C(j, k) / C(n, k)` is the probability that `k` draws without replacement
from an `n`-set all land in a fixed `j`-subset, and `(j / n) ^ k` is the same probability for
draws with replacement. In an ordered field the first is at most the second, and the gap is at
most `C(k, 2) / n`.

## Main statements

* `Nat.choose_div_choose_le_div_pow`: `C(j, k) / C(n, k) ≤ (j / n) ^ k` for `j ≤ n`.
* `Nat.div_pow_sub_choose_div_choose_le`: `(j / n) ^ k - C(j, k) / C(n, k) ≤ C(k, 2) / n` for
  `j ≤ n`.
-/

public section

namespace Nat

/-- Drawing without replacement is less likely to stay in a `j`-subset of an `n`-set than drawing
with replacement: `C(j, k) / C(n, k) ≤ (j / n) ^ k` for `j ≤ n`. -/
theorem choose_div_choose_le_div_pow {K : Type*} [Semifield K] [LinearOrder K]
    [IsStrictOrderedRing K] {j n : ℕ} (hjn : j ≤ n) (k : ℕ) :
    (j.choose k : K) / n.choose k ≤ ((j : K) / n) ^ k := by
  rcases lt_or_ge n k with hnk | hkn
  · rw [choose_eq_zero_of_lt (hjn.trans_lt hnk), cast_zero, zero_div]
    positivity
  rcases k.eq_zero_or_pos with rfl | hk
  · simp
  have hn : (0 : K) < n := by exact_mod_cast hk.trans_le hkn
  rw [div_pow, div_le_div_iff₀ (by exact_mod_cast choose_pos hkn) (pow_pos hn k)]
  exact_mod_cast (choose_mul_pow_le_choose_mul_pow hjn k).trans_eq (Nat.mul_comm _ _)

/-- The gap between drawing with and without replacement: for `j ≤ n`,
`(j / n) ^ k - C(j, k) / C(n, k) ≤ C(k, 2) / n`. -/
theorem div_pow_sub_choose_div_choose_le {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {j n : ℕ} (hjn : j ≤ n) (k : ℕ) :
    ((j : K) / n) ^ k - (j.choose k : K) / n.choose k ≤ (k.choose 2 : K) / n := by
  rcases n.eq_zero_or_pos with rfl | hn₀
  · cases k
    · simp
    · simp
  have hn : (0 : K) < n := by exact_mod_cast hn₀
  rcases lt_or_ge n k with hnk | hkn
  · -- `C(j, k) = 0`, `(j / n) ^ k ≤ 1` and `n ≤ C(k, 2)`
    rw [choose_eq_zero_of_lt (hjn.trans_lt hnk), cast_zero, zero_div, sub_zero,
      le_div_iff₀ hn]
    calc ((j : K) / n) ^ k * n ≤ 1 * n := by
          gcongr
          exact pow_le_one₀ (by positivity) (div_le_one_of_le₀ (by exact_mod_cast hjn) hn.le)
      _ ≤ k.choose 2 := by
          have : n ≤ (n + 1).choose 2 := by rw [choose_succ_succ, choose_one_right]; omega
          rw [one_mul]
          exact_mod_cast this.trans (choose_le_choose 2 hnk)
  rcases k with _ | k
  · simp
  -- `C(i, k + 1) = (i)_{k + 1} / (k + 1)!`, and `(n)_{k + 1} ≤ n ^ (k + 1)`
  have hdf (i : ℕ) : (i.choose (k + 1) : K) = i.descFactorial (k + 1) / (k + 1)! := by
    rw [descFactorial_eq_factorial_mul_choose, cast_mul,
      mul_div_cancel_left₀ _ (by positivity)]
  have hpos : (0 : K) < n.descFactorial (k + 1) := by exact_mod_cast descFactorial_pos.mpr hkn
  rw [hdf j, hdf n, div_div_div_cancel_right₀ (by positivity)]
  have h₁ : (j.descFactorial (k + 1) : K) / n ^ (k + 1) ≤
      j.descFactorial (k + 1) / n.descFactorial (k + 1) :=
    div_le_div_of_nonneg_left (by positivity) hpos
      (by exact_mod_cast descFactorial_le_pow n (k + 1))
  have h₂ : (j : K) ^ (k + 1) ≤ j.descFactorial (k + 1) + (k + 1).choose 2 * (j : K) ^ k := by
    exact_mod_cast pow_succ_le_descFactorial_succ_add j k
  have h₃ : (j : K) ^ k ≤ (n : K) ^ k := pow_le_pow_left₀ (cast_nonneg j) (by exact_mod_cast hjn) k
  calc
    ((j : K) / n) ^ (k + 1) - j.descFactorial (k + 1) / n.descFactorial (k + 1)
      ≤ ((j : K) ^ (k + 1) - j.descFactorial (k + 1)) / n ^ (k + 1) := by
        rw [div_pow, sub_div]
        exact sub_le_sub_left h₁ _
    _ ≤ (k + 1).choose 2 * (n : K) ^ k / n ^ (k + 1) := by
        gcongr
        linarith [mul_le_mul_of_nonneg_left h₃ (cast_nonneg (α := K) ((k + 1).choose 2))]
    _ = ((k + 1).choose 2 : K) / n := by
        rw [_root_.pow_succ', mul_div_mul_right _ _ (pow_pos hn k).ne']

end Nat
