/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Products of consecutive integers

Over `ℤ` the product `t * (t - 1)` of two consecutive integers is nonnegative, because no integer
lies strictly between `t - 1` and `t`. This is a genuinely integral statement: over `ℝ` it already
fails at `t = 1 / 2`, and over `ℕ` it is vacuous.

More generally `0 ≤ s * (s - δ)` for every integer `δ` with `|δ| ≤ 1`: the shifts `δ = 1` and
`δ = -1` give consecutive products, and `δ = 0` gives a square. The bound on `δ` is sharp.

The consecutive product `t * (t - 1)` is always even, so every integer satisfies `c ^ 2 ≡ c`
modulo `2`, and a finite sum of squares of integers has the parity of the sum of the integers. The
halved product `n * (n - 1) / 2` is an exact quotient. It satisfies the addition law
`T(n + k) = T(n) + T(k) + n k` and the reflection `T(1 - n) = T(n)`, and on natural numbers it is
the binomial coefficient `n.choose 2`.

## Main results

* `Int.zero_le_mul_sub_one` : `0 ≤ t * (t - 1)`.
* `Int.one_le_sq_sub_three_mul_add_three` : `1 ≤ n ^ 2 - 3 * n + 3`.
* `Int.zero_le_mul_sub_of_abs_le_one` : `0 ≤ s * (s - δ)` whenever `|δ| ≤ 1`.
* `Int.mul_sub_le_of_between` : a bound on `s * (s - ε)` at two integers holds between them.
* `Int.mul_sub_le_mul_sub_of_between` : between a minimum `m` or `m + 1` of
  `s ↦ s * (s - (2 m + 1))` and an integer `b`, the function is at most its value at `b`.
* `Int.two_dvd_sq_sub_self` : `2 ∣ c ^ 2 - c`.
* `Int.even_sum_sq_iff` : `∑ c i ^ 2` is even exactly when `∑ c i` is.
* `Int.two_mul_mul_sub_one_ediv_two` : `n * (n - 1) / 2` is an exact quotient.
* `Int.two_mul_mul_add_one_ediv_two` : `n * (n + 1) / 2` is an exact quotient.
* `Int.add_mul_add_sub_one_ediv_two` : the addition law for `n * (n - 1) / 2`.
* `Int.mul_add_one_ediv_two_add_mul_sub_one_ediv_two` : the adjacent halved products sum to `n²`.
* `Int.mul_add_one_ediv_two_eq` : the adjacent halved products differ by `n`.
* `Int.mul_sub_one_ediv_two_ne_zero` : `n * (n - 1) / 2 ≠ 0` for `n ∉ {0, 1}`.
* `Int.one_sub_mul_one_sub_sub_one_ediv_two` : the reflection `n ↦ 1 - n` fixes `n * (n - 1) / 2`.
* `Int.natCast_choose_two` : `n.choose 2 = n * (n - 1) / 2` for a natural number `n`.
-/

public section

namespace Int

/-- Two consecutive integers have nonnegative product: no integer lies strictly between `t - 1`
and `t`. -/
theorem zero_le_mul_sub_one (t : ℤ) : 0 ≤ t * (t - 1) := by
  rw [mul_sub_one, ← sq, sub_nonneg]
  exact le_self_sq t

/-- Every integer `n` satisfies `1 ≤ n ^ 2 - 3 * n + 3`: the difference of the two sides is the
product `(n - 1) * (n - 2)` of two consecutive integers. Over `ℝ` this fails at `n = 3 / 2`. -/
theorem one_le_sq_sub_three_mul_add_three (n : ℤ) : 1 ≤ n ^ 2 - 3 * n + 3 := by
  linear_combination zero_le_mul_sub_one (n - 1)

/-- For an integer `δ` with `|δ| ≤ 1`, the product `s * (s - δ)` is nonnegative: it is a square
for `δ = 0` and a product of consecutive integers for `δ = ±1`. The bound is sharp: if
`2 ≤ |δ|`, then `s * (s - δ) = 1 - |δ| < 0` at `s = Int.sign δ`. -/
theorem zero_le_mul_sub_of_abs_le_one {δ : ℤ} (hδ : |δ| ≤ 1) (s : ℤ) : 0 ≤ s * (s - δ) := by
  rcases abs_le_one_iff.mp hδ with rfl | rfl | rfl
  · rw [sub_zero]
    exact mul_self_nonneg s
  · exact zero_le_mul_sub_one s
  · -- for `δ = -1`, `s * (s + 1)` is the consecutive product `-s * (-s - 1)`
    linear_combination zero_le_mul_sub_one (-s)

/-- **Convexity of `s ↦ s * (s - ε)` on the integers.** A bound on its values at two integers `a`
and `b` bounds its values at every integer between them. -/
theorem mul_sub_le_of_between {ε a b s c : ℤ} (ha : a * (a - ε) ≤ c) (hb : b * (b - ε) ≤ c)
    (h₁ : min a b ≤ s) (h₂ : s ≤ max a b) : s * (s - ε) ≤ c := by
  -- `s` is no farther than one of the endpoints from the vertex `ε / 2` of the parabola.
  have key : (s - a) * (s + a - ε) ≤ 0 ∨ (s - b) * (s + b - ε) ≤ 0 := by
    rcases le_total a b with hab | hab <;>
      simp only [hab, min_eq_left, min_eq_right, max_eq_left, max_eq_right] at h₁ h₂ <;>
      rcases le_total (s + a) ε with h | h
    · exact Or.inl (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
    · exact Or.inr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    · exact Or.inr (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
    · exact Or.inl (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  rcases key with h | h <;> nlinarith

/-- On the integers, `s ↦ s * (s - (2 m + 1))` is minimal at `m` and `m + 1`; between either
minimum `a` and an integer `b` it is at most its value at `b`. Over `ℝ` this fails, since the real
minimum is at `m + 1 / 2`. -/
theorem mul_sub_le_mul_sub_of_between (m : ℤ) {a b s : ℤ} (ha : a = m ∨ a = m + 1)
    (h₁ : min a b ≤ s) (h₂ : s ≤ max a b) :
    s * (s - (2 * m + 1)) ≤ b * (b - (2 * m + 1)) :=
  -- At a minimum `a`, the gap to the value at `b` is the product `(b - m) (b - m - 1) ≥ 0`.
  mul_sub_le_of_between
    (by rcases ha with h | h <;> rw [h] <;> nlinarith [zero_le_mul_sub_one (b - m)]) le_rfl h₁ h₂

/-- Every integer satisfies `c ^ 2 ≡ c` modulo `2`, since `c * (c - 1)` is even. -/
theorem two_dvd_sq_sub_self (c : ℤ) : (2 : ℤ) ∣ c ^ 2 - c := by
  rw [sq, ← mul_sub_one]
  exact (even_mul_pred_self c).two_dvd

/-- A finite sum of squares of integers is even exactly when the sum of the integers is, since
`c ^ 2 ≡ c` modulo `2`. -/
theorem even_sum_sq_iff {ι : Type*} (s : Finset ι) (c : ι → ℤ) :
    Even (∑ i ∈ s, c i ^ 2) ↔ Even (∑ i ∈ s, c i) := by
  rw [← even_sub, ← Finset.sum_sub_distrib, even_iff_two_dvd]
  exact Finset.dvd_sum fun i _ => two_dvd_sq_sub_self (c i)

/-- `∑ mᵢ bᵢ` is even when `∑ mᵢ bᵢ²` is, since every `bᵢ² - bᵢ` is even. -/
theorem even_sum_mul_of_even_sum_mul_sq {ι : Type*} {s : Finset ι} {m b : ι → ℤ}
    (h : Even (∑ i ∈ s, m i * b i ^ 2)) : Even (∑ i ∈ s, m i * b i) := by
  have hd : Even (∑ i ∈ s, m i * b i ^ 2 - ∑ i ∈ s, m i * b i) := by
    rw [← Finset.sum_sub_distrib, even_iff_two_dvd]
    refine Finset.dvd_sum fun i _ ↦ ?_
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (two_dvd_sq_sub_self (b i))
  simpa using h.sub hd

/-- The halved product `m (m - 1) / 2` of consecutive integers is an exact quotient. -/
@[simp]
theorem two_mul_mul_sub_one_ediv_two (m : ℤ) : 2 * (m * (m - 1) / 2) = m * (m - 1) :=
  two_mul_ediv_two_of_even (even_mul_pred_self m)

/-- The halved product `m (m + 1) / 2` of consecutive integers is an exact quotient. -/
@[simp]
theorem two_mul_mul_add_one_ediv_two (m : ℤ) : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
  two_mul_ediv_two_of_even (even_mul_succ_self m)

/-- The addition law for the halved product of consecutive integers:
`T(n + k) = T(n) + T(k) + n k` for `T(m) = m (m - 1) / 2`. -/
theorem add_mul_add_sub_one_ediv_two (n k : ℤ) :
    (n + k) * (n + k - 1) / 2 = n * (n - 1) / 2 + k * (k - 1) / 2 + n * k := by
  refine mul_left_cancel₀ two_ne_zero ?_
  simp only [mul_add, two_mul_mul_sub_one_ediv_two]
  ring

/-- The halved products `n (n + 1) / 2` and `n (n - 1) / 2` sum to the square of `n`. -/
theorem mul_add_one_ediv_two_add_mul_sub_one_ediv_two (n : ℤ) :
    n * (n + 1) / 2 + n * (n - 1) / 2 = n ^ 2 := by
  refine mul_left_cancel₀ two_ne_zero ?_
  rw [mul_add, two_mul_mul_add_one_ediv_two, two_mul_mul_sub_one_ediv_two]
  ring

/-- The halved products `n (n + 1) / 2` and `n (n - 1) / 2` differ by `n`. -/
theorem mul_add_one_ediv_two_eq (n : ℤ) : n * (n + 1) / 2 = n * (n - 1) / 2 + n := by
  refine mul_left_cancel₀ two_ne_zero ?_
  rw [mul_add 2, two_mul_ediv_two_of_even (even_mul_succ_self n), two_mul_mul_sub_one_ediv_two]
  ring

/-- The halved product `n (n - 1) / 2` of consecutive integers vanishes only at `n = 0` and
`n = 1`. -/
theorem mul_sub_one_ediv_two_ne_zero {n : ℤ} (h₀ : n ≠ 0) (h₁ : n ≠ 1) : n * (n - 1) / 2 ≠ 0 := by
  have h₂ : 2 ≤ n * (n - 1) := by
    rcases le_or_gt n 0 with h | h
    · nlinarith [lt_of_le_of_ne h h₀]
    · nlinarith [show 2 ≤ n by omega]
  intro h
  have h₃ := two_mul_mul_sub_one_ediv_two n
  rw [h, mul_zero] at h₃
  linarith

/-- The reflection `n ↦ 1 - n` fixes the halved product `n (n - 1) / 2` of consecutive
integers. -/
theorem one_sub_mul_one_sub_sub_one_ediv_two (n : ℤ) :
    (1 - n) * (1 - n - 1) / 2 = n * (n - 1) / 2 := by
  congr 1
  ring

/-- On natural numbers the halved product `n (n - 1) / 2` is the binomial coefficient
`n.choose 2`. -/
theorem natCast_choose_two (n : ℕ) : ((n.choose 2 : ℕ) : ℤ) = n * ((n : ℤ) - 1) / 2 := by
  rcases n with _ | n
  · simp
  · rw [Nat.choose_two_right, Int.natCast_ediv]
    push_cast
    rw [add_sub_cancel_right]

end Int
