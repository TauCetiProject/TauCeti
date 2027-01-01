/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Qify
import Mathlib.Tactic.Ring

/-!
# Elementary identities for binomial coefficients

This file records arithmetic identities involving natural-number binomial coefficients.

Besides four identities and a parity formula for the second binomial coefficient, the
difference `C(n + 3, 3) - C(n + 1, 3) = (n + 1)²` of third binomial coefficients, the sum
`2ⁿ - 2` of the inner binomial coefficients `C(n, i)`, `0 < i < n`, and the sum `2ⁿ` of all of
them over the antidiagonal, it develops Vandermonde's convolution
`∑ i, C(A, i) * C(B, r - i) = C(A + B, r)` in the shape taken by factorial moments of a law
supported on such a convolution: each summand is weighted by the falling factorial `(i)ₘ` of
the summation index. The weighted sum is again a single binomial coefficient,
`(A)ₘ * C(A + B - m, r - m)`, because `(i)ₘ` lowers both indices of `C(A, i)` at once.

## Main results

* `Nat.choose_two_add_mul_succ_div_two`: the sum of the second binomial coefficient and
  the triangular number is the corresponding square.
* `Nat.mul_add_succ_self_div_two_eq_succ_choose_two_add`:
  `p * (q + (p + 1)) / 2 = C(p + 1, 2) + p * q / 2`.
* `Nat.add_choose_two`: the second binomial coefficient of a sum, with its cross term.
* `Nat.mul_sub_le_choose_two`: the product `k * (n - k)` of two complementary parts of `n` is
  at most `n.choose 2`.
* `Nat.le_succ_choose_two`: the triangular number `C(n + 1, 2)` is at least `n`.
* `Nat.add_three_choose_three`: `C(n + 3, 3) = C(n + 1, 3) + (n + 1)²`.
* `Nat.two_mul_choose_two_add_mul`: `2 C(a, 2) + ab = a(a + b - 1)`, and its form
  `Nat.two_mul_choose_two_add_mul_sub`: `2 C(i, 2) + i (n - i) = (n - 1) i` for `i ≤ n`.
* `Nat.sq_eq_add_two_mul_choose_two`: `n² = n + 2 C(n, 2)`.
* `Nat.add_choose_two_add_choose_two`: `C(m + i, 2) + C(i, 2) = (m + i - 1) i + C(m, 2)`.
* `Nat.pow_three_sub_self_eq_mul_choose_two`: `g³ - g = (2g + 2) · C(g, 2)`.
* `Nat.six_mul_choose_three`, `Nat.twentyFour_mul_choose_four`: the closed forms
  `6 C(n + 3, 3) = (n + 3)(n + 2)(n + 1)` and `24 C(n + 4, 4) = (n + 4)(n + 3)(n + 2)(n + 1)`.
* `Nat.even_choose_two_iff`, `Nat.neg_one_pow_choose_two`: `C(m, 2)` and `⌊m / 2⌋` have the same
  parity, so `(-1) ^ C(m, 2) = (-1) ^ ⌊m / 2⌋`.
* `Nat.neg_one_pow_succ_choose_two_mul_neg_one_pow`: the step
  `(-1) ^ C(m + 1, 2) * (-1) ^ m = (-1) ^ C(m, 2)`.
* `Nat.neg_one_pow_add_add_one_choose_two_mul`: the Koszul sign
  `(-1) ^ C(p + q + 1, 2) * (-1) ^ C(q + 1, 2) * (-1) ^ C(p + 1, 2) = (-1) ^ (p q)`.
* `Nat.sum_Icc_choose_eq_two_pow_sub_two`: the binomial coefficients `C(n, i)`, `0 < i < n`,
  sum to `2ⁿ - 2`.
* `Nat.sum_antidiagonal_choose`: the binomial coefficients `C(n, i)`, `i + j = n`, sum to `2ⁿ`.
* `Nat.descFactorial_mul_choose`: a falling factorial of the lower index lowers both indices,
  `(i)ₘ * C(A, i) = (A)ₘ * C(A - m, i - m)`.
* `Nat.sum_range_descFactorial_mul_choose_mul_choose`: Vandermonde's convolution weighted by a
  falling factorial of the summation index.
* `Nat.add_choose_mul_choose_mul_choose`: choosing `r` of `i` objects and `s` of `j` objects
  factors through choosing `r + s` of all `i + j` objects.
* `Nat.add_choose_mul_mul_eq_mul_pred_mul_choose`: marking one element in each block of a partition.
* `Nat.add_ascFactorial_mul_multichoose`: a rising factorial absorbed into a multiset
  coefficient, `(r + k)⁽ᵐ⁾ * multichoose r k = r⁽ᵐ⁾ * multichoose (r + m) k`.
* `Nat.multichoose_mul_factorial_mul_factorial`: `(n + 1) multichoose k · n! · k! = (n + k)!`.
* `Nat.multichoose_three`: `multichoose 3 n = C(n + 2, 2)`.
* `Nat.mem_filter_range_not_dvd_choose`: among `k ≤ n`, the condition `p ∤ n choose k` alone
  decides membership, since `n choose k = 0` for `k > n`.
* `Nat.add_one_mul_choose_succ_add_sub_mul_choose`: the weighted Pascal identity
  `(j + 1) * C(m + 1, n + 1) + (n - j) * C(m, n + 1) = (j + 1 + (m - n)) * C(m, n)` for `j ≤ n`.
* `Nat.choose_mul_choose_sub_one_eq`:
  `C(n, k) C(n - k - 1, k - 1) = C(n - 1, k - 1) (C(n - k, k) + C(n - k - 1, k - 1))`
  for `n, k ≠ 0`.

## References

* R. L. Graham, D. E. Knuth, O. Patashnik, *Concrete Mathematics*, 2nd ed., Addison-Wesley, 1994,
  Section 5.1 (the absorption identity and Vandermonde's convolution, equation (5.27)).
-/

public section

open Finset

namespace Nat

/-- The sum of `N.choose 2` and the `N`th triangular number is `N ^ 2`. -/
theorem choose_two_add_mul_succ_div_two (N : ℕ) :
    N.choose 2 + N * (N + 1) / 2 = N * N := by
  rw [choose_two_right]
  apply Nat.mul_right_cancel (by norm_num : 0 < 2)
  rw [add_mul, Nat.div_mul_cancel (even_mul_pred_self N).two_dvd,
    Nat.div_mul_cancel (even_mul_succ_self N).two_dvd]
  by_cases hN : N = 0
  · simp [hN]
  · rw [← mul_add]
    have hsum : N - 1 + (N + 1) = 2 * N := by omega
    rw [hsum]
    ring

/-- Adding `p + 1` to the second factor increases `p * q / 2` by `(p + 1).choose 2`. -/
theorem mul_add_succ_self_div_two_eq_succ_choose_two_add (p q : ℕ) :
    p * (q + (p + 1)) / 2 = (p + 1).choose 2 + p * q / 2 := by
  obtain ⟨k, hk⟩ := (even_mul_succ_self p).two_dvd
  have hc : (p + 1).choose 2 = k := by
    rw [choose_two_right, Nat.add_sub_cancel, mul_comm, hk]
    omega
  rw [hc, mul_add, hk]
  omega

/-- The second binomial coefficient of a sum: `C(m + n, 2) = C(m, 2) + C(n, 2) + mn`. -/
theorem add_choose_two (m n : ℕ) : (m + n).choose 2 = m.choose 2 + n.choose 2 + m * n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have h1 : (m + (n + 1)).choose 2 = (m + n).choose 1 + (m + n).choose 2 := by
        rw [← add_assoc]
        exact choose_succ_succ (m + n) 1
      have h2 : (n + 1).choose 2 = n.choose 1 + n.choose 2 := choose_succ_succ n 1
      rw [h1, h2, ih, choose_one_right, choose_one_right]
      ring

/-- Splitting `n` into two parts `k` and `n - k` gives a product at most `n.choose 2`. -/
theorem mul_sub_le_choose_two (k n : ℕ) : k * (n - k) ≤ n.choose 2 := by
  rcases le_or_gt k n with hk | hk
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_sub_cancel_left, Nat.add_choose_two]
    exact Nat.le_add_left _ _
  · rw [Nat.sub_eq_zero_of_le (by omega), mul_zero]
    exact Nat.zero_le _

/-- `C(r + 1, 2) = C(r, 2) + r`. -/
theorem succ_choose_two (r : ℕ) : (r + 1).choose 2 = r.choose 2 + r := by
  simpa using add_choose_two r 1

/-- The triangular number `C(n + 1, 2)` is at least `n`. -/
theorem le_succ_choose_two (n : ℕ) : n ≤ (n + 1).choose 2 :=
  succ_choose_two n ▸ Nat.le_add_left _ _

/-- Raising the upper index of `C(·, 3)` by two adds a square:
`C(n + 3, 3) = C(n + 1, 3) + (n + 1)²`, that is `C(n + 3, 3) - C(n + 1, 3) = (n + 1)²`. -/
theorem add_three_choose_three (n : ℕ) : (n + 3).choose 3 = (n + 1).choose 3 + (n + 1) ^ 2 := by
  have h₃ := choose_succ_succ' (n + 2) 2
  have h₂ := choose_succ_succ' (n + 1) 2
  have h₁ := choose_succ_succ' (n + 1) 1
  have h := add_one_mul_choose_eq n 1
  simp only [add_assoc, Nat.reduceAdd, choose_one_right] at h₃ h₂ h₁ h
  rw [h₃, h₂, h₁]
  nlinarith [h]

/-- Twice `C(a, 2)`, plus `ab`, is `a(a + b - 1)`, with truncated subtraction. -/
theorem two_mul_choose_two_add_mul (a b : ℕ) : 2 * a.choose 2 + a * b = a * (a + b - 1) := by
  rcases a with _ | a
  · simp
  · have := add_one_mul_choose_eq a 1
    simp only [choose_one_right, Nat.add_right_comm a 1 b, Nat.add_sub_cancel] at this ⊢
    linarith

/-- The ordered pairs from `n` elements consist of `n` diagonal pairs and two orderings
of each unordered pair of distinct elements. -/
theorem sq_eq_add_two_mul_choose_two (n : ℕ) : n ^ 2 = n + 2 * n.choose 2 := by
  have h := two_mul_choose_two_add_mul n 1
  simp only [mul_one, Nat.add_sub_cancel, ← sq] at h
  omega

/-- `2 C(i, 2) + i (n - i) = (n - 1) i` for `i ≤ n`, that is `i(i-1) + i(n-i) = i(n-1)`. -/
theorem two_mul_choose_two_add_mul_sub {n i : ℕ} (hi : i ≤ n) :
    2 * i.choose 2 + i * (n - i) = (n - 1) * i := by
  rw [two_mul_choose_two_add_mul, Nat.add_sub_cancel' hi, mul_comm]

/-- `C(m + i, 2) + C(i, 2) = (m + i - 1) i + C(m, 2)`. -/
theorem add_choose_two_add_choose_two (m i : ℕ) :
    (m + i).choose 2 + i.choose 2 = (m + i - 1) * i + m.choose 2 := by
  rcases Nat.eq_zero_or_pos (m + i) with h | h
  · simp [Nat.eq_zero_of_add_eq_zero_left h, Nat.eq_zero_of_add_eq_zero_right h]
  qify [h]
  push_cast [Nat.cast_choose_two]
  ring

/-- `g³ - g = (2g + 2) · C(g, 2)`. -/
theorem pow_three_sub_self_eq_mul_choose_two (g : ℕ) :
    g ^ 3 - g = (2 * g + 2) * g.choose 2 := by
  have h2 : g.choose 2 * 2 = g * (g - 1) := by
    rw [choose_two_right, Nat.div_mul_cancel g.even_mul_pred_self.two_dvd]
  rcases g with _ | g
  · simp
  · rw [Nat.add_sub_cancel] at h2
    have h : (2 * (g + 1) + 2) * (g + 1).choose 2 = (g + 2) * ((g + 1) * g) := by
      rw [← h2]
      ring
    rw [h]
    exact Nat.sub_eq_of_eq_add (by ring)

/-- The closed form `6 C(n + 3, 3) = (n + 3)(n + 2)(n + 1)`. -/
theorem six_mul_choose_three (n : ℕ) :
    6 * (n + 3).choose 3 = (n + 3) * (n + 2) * (n + 1) := by
  rw [show (6 : ℕ) = (3 : ℕ).factorial from rfl, ← descFactorial_eq_factorial_mul_choose]
  simp [descFactorial_succ]
  ring

/-- The closed form `24 C(n + 4, 4) = (n + 4)(n + 3)(n + 2)(n + 1)`. -/
theorem twentyFour_mul_choose_four (n : ℕ) :
    24 * (n + 4).choose 4 = (n + 4) * (n + 3) * (n + 2) * (n + 1) := by
  rw [show (24 : ℕ) = (4 : ℕ).factorial from rfl, ← descFactorial_eq_factorial_mul_choose]
  simp [descFactorial_succ]
  ring

/-- `C(m, 2)` and `⌊m / 2⌋` have the same parity: going from `m` to `m + 2` adds `2m + 1` to the
first and `1` to the second. -/
theorem even_choose_two_iff (m : ℕ) : Even (m.choose 2) ↔ Even (m / 2) := by
  induction m using twoStepInduction with
  | zero => decide
  | one => decide
  | more m ih _ =>
    have h : (m + 2).choose 2 = m.choose 2 + 2 * m + 1 := by
      rw [add_choose_two, choose_self]
      ring
    rw [h, show (m + 2) / 2 = m / 2 + 1 by omega]
    simp [even_add_one, parity_simps, ih]

/-- The sign `(-1) ^ C(m, 2)` of the order-reversing permutation of `m` letters is
`(-1) ^ ⌊m / 2⌋`. -/
theorem neg_one_pow_choose_two {R : Type*} [Monoid R] [HasDistribNeg R] (m : ℕ) :
    (-1 : R) ^ m.choose 2 = (-1) ^ (m / 2) :=
  neg_one_pow_congr (even_choose_two_iff m)

/-- Raising `m` to `m + 1` multiplies the sign `(-1) ^ C(m, 2)` by `(-1) ^ m`, since
`C(m + 1, 2) = C(m, 2) + m`; equivalently `(-1) ^ C(m + 1, 2) * (-1) ^ m = (-1) ^ C(m, 2)`. -/
theorem neg_one_pow_succ_choose_two_mul_neg_one_pow {R : Type*} [Monoid R] [HasDistribNeg R]
    (m : ℕ) : (-1 : R) ^ (m + 1).choose 2 * (-1) ^ m = (-1) ^ m.choose 2 := by
  rw [choose_succ_succ', choose_one_right, add_comm, pow_add, mul_assoc, ← pow_add,
    Even.neg_one_pow ⟨m, rfl⟩, mul_one]

/-- The signs `(-1) ^ C(p + q + 1, 2)`, `(-1) ^ C(q + 1, 2)` and `(-1) ^ C(p + 1, 2)` of the
reversals of `p + q + 1`, `q + 1` and `p + 1` letters multiply to the Koszul sign `(-1) ^ (p q)`,
since `C(p + q + 1, 2) = C(p + 1, 2) + C(q + 1, 2) + p q`. -/
theorem neg_one_pow_add_add_one_choose_two_mul {R : Type*} [Monoid R] [HasDistribNeg R]
    (p q : ℕ) :
    (-1 : R) ^ (p + q + 1).choose 2 * ((-1) ^ (q + 1).choose 2 * (-1) ^ (p + 1).choose 2) =
      (-1) ^ (p * q) := by
  rw [← pow_add, ← pow_add, choose_succ_succ' (p + q), add_choose_two, choose_succ_succ' q,
    choose_succ_succ' p, choose_one_right, choose_one_right, choose_one_right]
  exact neg_one_pow_congr (by simp only [Nat.reduceAdd, Nat.even_iff]; omega)

/-- The binomial coefficients `C(n, i)` with `0 < i < n` sum to `2ⁿ - 2`. -/
theorem sum_Icc_choose_eq_two_pow_sub_two (n : ℕ) :
    ∑ i ∈ Icc 1 (n - 1), n.choose i = 2 ^ n - 2 := by
  rcases n with _ | n
  · simp
  have h := sum_range_choose (n + 1)
  rw [sum_range_succ, sum_range_succ'] at h
  rw [Nat.add_sub_cancel, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, add_comm 1]
  simp at h
  omega

/-- The binomial coefficients `C(n, i)`, summed over the antidiagonal `i + j = n`, sum to `2ⁿ`:
the antidiagonal form of `Nat.sum_range_choose`. -/
theorem sum_antidiagonal_choose (n : ℕ) : ∑ ij ∈ antidiagonal n, n.choose ij.1 = 2 ^ n := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact sum_range_choose n

/-- **A falling factorial of the lower index lowers both indices of a binomial coefficient:**
`(i)ₘ * C(A, i) = (A)ₘ * C(A - m, i - m)` for `m ≤ i`.

Both sides count the pairs consisting of an `i`-element subset of an `A`-element set and an
ordered `m`-tuple of distinct elements of that subset. The hypothesis `m ≤ i` is needed: for
`i < m` the left-hand side vanishes while the right-hand side need not. -/
theorem descFactorial_mul_choose {m i : ℕ} (hmi : m ≤ i) (A : ℕ) :
    i.descFactorial m * A.choose i = A.descFactorial m * (A - m).choose (i - m) := by
  rw [descFactorial_eq_factorial_mul_choose, descFactorial_eq_factorial_mul_choose,
    mul_assoc, mul_assoc, mul_comm (i.choose m) (A.choose i), choose_mul hmi]

/-- For `j ≤ w` and any `l`, `j! * C(w, l) * (w - l).descFactorial (w - j) =
w! * C(j, l)`. Both sides vanish when `j < l`. -/
theorem factorial_mul_choose_mul_descFactorial {w j l : ℕ} (hj : j ≤ w) :
    j ! * w.choose l * (w - l).descFactorial (w - j) = w ! * j.choose l := by
  rcases le_or_gt l j with hl | hl
  · have h1 := Nat.choose_mul_factorial_mul_factorial (hl.trans hj)
    have h2 := Nat.choose_mul_factorial_mul_factorial hl
    have h3 := Nat.factorial_mul_descFactorial (n := w - l) (k := w - j) (by omega)
    rw [show w - l - (w - j) = j - l by omega, mul_comm] at h3
    have hpos : 0 < l ! * (j - l)! := Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc j ! * w.choose l * (w - l).descFactorial (w - j) * (l ! * (j - l)!)
        = j ! * (w.choose l * l ! * ((w - l).descFactorial (w - j) * (j - l)!)) := by ring
      _ = j ! * w ! := by rw [h3, h1]
      _ = w ! * j.choose l * (l ! * (j - l)!) := by rw [← h2]; ring
  · rw [choose_eq_zero_of_lt hl, mul_zero]
    rcases le_or_gt l w with hlw | hlw
    · rw [descFactorial_eq_zero_iff_lt.mpr (show w - l < w - j by omega), mul_zero]
    · rw [choose_eq_zero_of_lt hlw, mul_zero, zero_mul]

/-- **A rising factorial absorbed into a multiset coefficient:**
`(r + k)⁽ᵐ⁾ * multichoose r k = r⁽ᵐ⁾ * multichoose (r + m) k`, where `n⁽ᵐ⁾` is the rising
factorial `n.ascFactorial m` and `multichoose r k = C(r + k - 1, k)`.

No hypothesis is needed: for `r = 0` both sides vanish unless `k = m = 0`. -/
theorem add_ascFactorial_mul_multichoose (r m k : ℕ) :
    (r + k).ascFactorial m * r.multichoose k = r.ascFactorial m * (r + m).multichoose k := by
  -- Multiplying by `k !` turns both sides into `r⁽ᵏ⁺ᵐ⁾`, since `k ! * multichoose r k = r⁽ᵏ⁾`.
  apply Nat.eq_of_mul_eq_mul_left (factorial_pos k)
  calc k ! * ((r + k).ascFactorial m * r.multichoose k)
      = r.ascFactorial k * (r + k).ascFactorial m := by
        rw [ascFactorial_eq_factorial_mul_choose' r k, multichoose_eq]; ring
    _ = r.ascFactorial m * (r + m).ascFactorial k := by
      rw [ascFactorial_mul_ascFactorial, ascFactorial_mul_ascFactorial, add_comm k m]
    _ = k ! * (r.ascFactorial m * (r + m).multichoose k) := by
      rw [ascFactorial_eq_factorial_mul_choose' (r + m) k, multichoose_eq]; ring

/-- Multichoose numbers with factorials cleared: `(n + 1) multichoose k · n! · k! = (n + k)!`. -/
theorem multichoose_mul_factorial_mul_factorial (n k : ℕ) :
    (n + 1).multichoose k * (n ! * k !) = (n + k)! := by
  rw [multichoose_eq, show n + 1 + k - 1 = n + k by omega, ← mul_assoc]
  exact add_choose_mul_factorial_mul_factorial _ _

/-- The multiset coefficients with three kinds of objects are the second binomial coefficients:
`multichoose 3 n = C(n + 2, 2)`. -/
theorem multichoose_three (n : ℕ) : multichoose 3 n = (n + 2).choose 2 := by
  have h : 3 + n - 1 = n + 2 := by omega
  rw [multichoose_eq, h, choose_symm_add]

/-- **Vandermonde's convolution weighted by a falling factorial of the summation index.**

Weighting the `i`th summand of `∑ i, C(A, i) * C(B, r - i) = C(A + B, r)` by `(i)ₘ` multiplies
the value by `(A)ₘ` and lowers both indices by `m`. After division by `C(A + B, r)`, the cases
`m = 1` and `m = 2` give the first two factorial moments of a hypergeometric law. -/
theorem sum_range_descFactorial_mul_choose_mul_choose {m r : ℕ} (hmr : m ≤ r) (A B : ℕ) :
    ∑ i ∈ range (r + 1), i.descFactorial m * (A.choose i * B.choose (r - i)) =
      A.descFactorial m * (A + B - m).choose (r - m) := by
  -- Only the indices `m ≤ i` contribute, since `(i)ₘ` vanishes below `m`.
  have hsub : Ico m (r + 1) ⊆ range (r + 1) := fun i hi => mem_range.2 (mem_Ico.1 hi).2
  have hvanish : ∀ i ∈ range (r + 1), i ∉ Ico m (r + 1) →
      i.descFactorial m * (A.choose i * B.choose (r - i)) = 0 := by
    intro i hi hni
    simp only [mem_range] at hi
    simp only [mem_Ico, not_and, not_lt] at hni
    simp [descFactorial_eq_zero_iff_lt.2 (by omega : i < m)]
  -- After shifting the index by `m`, the weight becomes the constant `(A)ₘ` and what is left
  -- is the unweighted convolution of `A - m` with `B`.
  have key : ∑ i ∈ range (r + 1), i.descFactorial m * (A.choose i * B.choose (r - i)) =
      A.descFactorial m * (A - m + B).choose (r - m) := by
    have hrange : r + 1 - m = r - m + 1 := by omega
    rw [← sum_subset hsub hvanish, sum_Ico_eq_sum_range,
      hrange, add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ (A - m).choose i * B.choose j) (r - m), mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have hri : r - (m + i) = r - m - i := by omega
    rw [hri, ← mul_assoc, descFactorial_mul_choose (le_add_right m i) A,
      Nat.add_sub_cancel_left, mul_assoc]
  -- The two ways of subtracting `m` agree unless `A < m`, where `(A)ₘ` is zero anyway.
  rcases le_or_gt m A with hmA | hmA
  · have hsub_add : A + B - m = A - m + B := by omega
    rwa [hsub_add]
  · rw [descFactorial_eq_zero_iff_lt.2 hmA] at key ⊢
    simpa using key

/-- **Choosing from two blocks at once.** Choosing an `i`-element block of `i + j` objects, then
`r` elements of that block and `s` elements of its complement, amounts to choosing the `r + s`
selected elements first, then which `r` of them lie in the block, and finally which `j - s` of the
unselected elements lie in the complement:
`C(i + j, i) * C(i, r) * C(j, s) = C(i + j, r + s) * C(r + s, r) * C(i + j - (r + s), j - s)`.

In particular `C(i + j, r + s)` divides `C(i + j, i) * C(i, r) * C(j, s)`. -/
theorem add_choose_mul_choose_mul_choose {i j r s : ℕ} (hs : s ≤ j) :
    (i + j).choose i * i.choose r * j.choose s =
      (i + j).choose (r + s) * (r + s).choose r * (i + j - (r + s)).choose (j - s) := by
  rcases le_or_gt r i with hr | hr
  swap
  · rw [choose_eq_zero_of_lt hr, mul_zero, zero_mul]
    rcases le_or_gt (r + s) (i + j) with h | h
    · rw [choose_eq_zero_of_lt (by omega : i + j - (r + s) < j - s), mul_zero]
    · rw [choose_eq_zero_of_lt h, zero_mul, zero_mul]
  rw [choose_mul hr, choose_symm_of_eq_add (by omega : i + j - r = i - r + j), mul_assoc,
    choose_mul hs, ← mul_assoc, choose_mul (le_add_right r s),
    Nat.add_sub_cancel_left, Nat.sub_sub]

/-- Marking one member of an `a`-element subset and one member of its `b`-element complement
gives the same count as first choosing the two marked elements in order, then choosing the
remaining `a - 1` members of the subset. -/
theorem add_choose_mul_mul_eq_mul_pred_mul_choose {a b : ℕ} (ha : 0 < a) :
    (a + b).choose a * (a * b) =
      ((a + b) * (a + b - 1)) * (a + b - 2).choose (a - 1) := by
  have h := add_choose_mul_choose_mul_choose (i := b) (j := a) (r := 1) (s := 1)
    (Nat.one_le_iff_ne_zero.mpr ha.ne')
  rw [Nat.add_comm b a, ← choose_symm_add (a := a) (b := b)] at h
  simp only [choose_one_right] at h
  have htwo : (a + b).choose 2 * 2 = (a + b) * (a + b - 1) := by
    simpa [Nat.mul_comm 2] using two_mul_choose_two_add_mul (a + b) 0
  calc
    _ = (a + b).choose a * b * a := by ring
    _ = ((a + b).choose 2 * 2) * (a + b - 2).choose (a - 1) := h
    _ = _ := by rw [htwo]

/-- Membership in the set of `k ≤ n` with `p ∤ n choose k` only depends on the divisibility:
`n choose k = 0` is divisible by `p` for `k > n`. -/
theorem mem_filter_range_not_dvd_choose {p n k : ℕ} :
    k ∈ {k ∈ range (n + 1) | ¬p ∣ n.choose k} ↔ ¬p ∣ n.choose k := by
  refine ⟨fun h ↦ (mem_filter.mp h).2, fun h ↦ mem_filter.mpr ⟨mem_range.mpr ?_, h⟩⟩
  by_contra! hk
  exact h (by simp [choose_eq_zero_of_lt (lt_of_succ_le hk)])

/-- Weighted Pascal identity combining `(m + 1).choose (n + 1)` and `m.choose (n + 1)` into
`m.choose n` when `j ≤ n`. -/
theorem add_one_mul_choose_succ_add_sub_mul_choose {m n j : ℕ} (hjn : j ≤ n) :
    (j + 1) * (m + 1).choose (n + 1) + (n - j) * m.choose (n + 1) =
      (j + 1 + (m - n)) * m.choose n := by
  rw [choose_succ_succ']
  have hsub : j + 1 + (n - j) = n + 1 := by omega
  calc
    (j + 1) * (m.choose n + m.choose (n + 1)) + (n - j) * m.choose (n + 1)
        = (j + 1) * m.choose n + (j + 1 + (n - j)) * m.choose (n + 1) := by ring
    _ = (j + 1) * m.choose n + (n + 1) * m.choose (n + 1) := by rw [hsub]
    _ = (j + 1) * m.choose n + (m - n) * m.choose n := by
      rw [mul_comm (n + 1), choose_succ_right_eq, mul_comm (m.choose n)]
    _ = (j + 1 + (m - n)) * m.choose n := by ring

/-- For `n, k ≠ 0`, `C(n, k) C(n - k - 1, k - 1) = C(n - 1, k - 1) (C(n - k, k) +
C(n - k - 1, k - 1))`. -/
theorem choose_mul_choose_sub_one_eq {n k : ℕ} (hn : n ≠ 0) (hk : k ≠ 0) :
    n.choose k * (n - k - 1).choose (k - 1) =
      (n - 1).choose (k - 1) * ((n - k).choose k + (n - k - 1).choose (k - 1)) := by
  obtain ⟨n, rfl⟩ := exists_eq_succ_of_ne_zero hn
  obtain ⟨k, rfl⟩ := exists_eq_succ_of_ne_zero hk
  simp only [succ_eq_add_one, Nat.add_sub_cancel, Nat.add_sub_add_right]
  rcases lt_or_ge n k with hnk | hnk
  · simp [choose_eq_zero_of_lt hnk, choose_eq_zero_of_lt (succ_lt_succ hnk)]
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hnk
  rcases p with _ | q
  · simp
  -- Multiplied by `k + 1`, both sides are `(k + q + 2) * C(k + q + 1, k) * C(q, k)`, by the
  -- absorption identities `h₁` and `h₂`.
  have h₁ := add_one_mul_choose_eq (k + (q + 1)) k
  have h₂ := add_one_mul_choose_eq q k
  rw [show k + (q + 1) - k = q + 1 by omega, Nat.add_sub_cancel]
  refine Nat.eq_of_mul_eq_mul_right (by omega : 0 < k + 1) ?_
  linear_combination (k + (q + 1)).choose k * h₂ - q.choose k * h₁

end Nat
