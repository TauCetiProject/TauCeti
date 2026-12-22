/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Data.Nat.Factorial.Basic

/-!
# Comparison of binomial coefficient ratios

The ratio choose k m / choose n m is the probability that m draws without
replacement all land in a fixed k-subset of an n-element set. This is bounded by
(k / n)^m, the corresponding probability for draws with replacement. In an ordered field
the gap between the two is at most `C(m, 2) / n`.

## Main statements

* `Nat.choose_mul_pow_le_choose_mul_pow`: `C(k, m) n ^ m ≤ C(n, m) k ^ m` for `k ≤ n`.
* `Nat.choose_div_choose_le_div_pow`: `C(j, k) / C(n, k) ≤ (j / n) ^ k` for `j ≤ n`.
* `Nat.div_pow_sub_choose_div_choose_le`: `(j / n) ^ k - C(j, k) / C(n, k) ≤ C(k, 2) / n` for
  `j ≤ n`.
* `Nat.choose_mul_choose_le_choose_mul_choose`: `C(n, j) C(m, k) ≤ C(n, k) C(m, j)` for
  `k ≤ j` and `n ≤ m`: the ratio `C(m, j) / C(n, j)` is nondecreasing in `j`.
-/

public section

namespace Nat

/-- Cross-multiplied comparison of the binomial coefficient ratio with the power ratio.
The inequality also holds when one of the binomial coefficients vanishes. -/
theorem choose_mul_pow_le_choose_mul_pow {k n : ℕ} (hkn : k ≤ n) (m : ℕ) :
    k.choose m * n ^ m ≤ n.choose m * k ^ m := by
  apply Nat.le_of_mul_le_mul_right (c := m !) _ (factorial_pos _)
  have hprod (a b : ℕ) :
      a.choose m * b ^ m * m ! = ∏ i ∈ Finset.range m, (a - i) * b := by
    have hfactor : a.choose m * b ^ m * m ! = (m ! * a.choose m) * b ^ m := by ac_rfl
    rw [hfactor, ← descFactorial_eq_factorial_mul_choose, descFactorial_eq_prod_range,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [hprod, hprod]
  exact Finset.prod_le_prod fun i _ ↦ by
    rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm n k]
    exact Nat.sub_le_sub_left (Nat.mul_le_mul_left i hkn) _

/-- A multiplicative upper bound on the ratio of binomial coefficients also bounds the
ratio of the corresponding powers. -/
theorem pow_le_mul_pow_of_choose_le_mul_choose {k n m N : ℕ} (hm : m ≤ k) (hkn : k ≤ n)
    (h : n.choose m ≤ N * k.choose m) : n ^ m ≤ N * k ^ m := by
  apply Nat.le_of_mul_le_mul_left (c := k.choose m) _ (choose_pos hm)
  calc
    k.choose m * n ^ m ≤ n.choose m * k ^ m := choose_mul_pow_le_choose_mul_pow hkn m
    _ ≤ (N * k.choose m) * k ^ m := Nat.mul_le_mul_right _ h
    _ = k.choose m * (N * k ^ m) := by ac_rfl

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

/-- The ratio `C(m, j) / C(n, j)` of binomial coefficients with `n ≤ m` is nondecreasing in `j`,
in cross-multiplied form: `C(n, j) C(m, k) ≤ C(n, k) C(m, j)` for `k ≤ j`. Both sides vanish for
`j > m`, and the left side for `j > n`. -/
theorem choose_mul_choose_le_choose_mul_choose {n m j k : ℕ} (hnm : n ≤ m) (hkj : k ≤ j) :
    n.choose j * m.choose k ≤ n.choose k * m.choose j := by
  induction m, hnm using Nat.le_induction with
  | base => rw [Nat.mul_comm]
  | succ m hnm ih =>
    rcases lt_or_ge m j with hmj | hjm
    · rw [choose_eq_zero_of_lt (by omega : n < j), zero_mul]
      exact Nat.zero_le _
    -- Multiply by `(m + 1 - k) (m + 1 - j) > 0`; `C(m + 1, i) (m + 1 - i) = C(m, i) (m + 1)`.
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.mul_pos (by omega : 0 < m + 1 - k)
      (by omega : 0 < m + 1 - j))
    calc n.choose j * (m + 1).choose k * ((m + 1 - k) * (m + 1 - j))
        = n.choose j * ((m + 1).choose k * (m + 1 - k)) * (m + 1 - j) := by ring
      _ = n.choose j * m.choose k * (m + 1) * (m + 1 - j) := by rw [← choose_mul_succ_eq]; ring
      _ ≤ n.choose k * m.choose j * (m + 1) * (m + 1 - k) := by gcongr
      _ = n.choose k * ((m + 1).choose j * (m + 1 - j)) * (m + 1 - k) := by
        rw [← choose_mul_succ_eq]; ring
      _ = n.choose k * (m + 1).choose j * ((m + 1 - k) * (m + 1 - j)) := by ring

end Nat
