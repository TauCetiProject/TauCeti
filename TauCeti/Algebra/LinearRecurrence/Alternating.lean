/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Int.Even
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Order.Monotone.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.LinearRecurrence.Monotone

/-!
# The alternating rank-two recurrence

For elements `b`, `c`, `x₀`, `x₁` of a commutative ring, `TauCeti.rankTwoDenom b c x₀ x₁` is the
sequence with initial values `x₀`, `x₁` satisfying

`d (n + 2) = (if Even n then b else c) * d (n + 1) - d n`,

which alternates the multipliers `b` and `c`. Let `b` and `c` be positive integers, and mutate a
cluster seed alternately in two directions `i, j, i, …`, where its exchange matrix `B` has
`|B j i| = b` and `|B i j| = c`. If `4 ≤ b * c`, the two coordinates of the denominator vectors of
the new variables, the `i`-coordinate first and the `j`-coordinate second, follow this recurrence,
starting from `(1, c)` and from `(0, 1)`. For `b * c ≤ 3` they do not: the cluster variables
obtained by these alternating mutations then repeat periodically. For instance, when `b = c = 1`
the fifth new variable is an initial variable, with denominator vector `(0, -1)`, whereas the
recurrence gives `(-1, -1)`. Stepping by four gives the constant-coefficient recurrence
`d (n + 4) = (b * c - 2) * d (n + 2) - d n`, so for integers with `4 ≤ b * c` the results of
`TauCeti.Algebra.LinearRecurrence.Monotone` apply to the even and odd subsequences.

## Main results

* `TauCeti.rankTwoDenom_add_four`: the four-step constant-coefficient recurrence.
* `TauCeti.eq_rankTwoDenom`: every solution of the alternating recurrence is `rankTwoDenom`.
* `TauCeti.rankTwoDenom_first_pos` and `TauCeti.rankTwoDenom_second_nonneg`: the integer
  solution starting from `(1, c)` is positive when `1 ≤ c` and `4 ≤ b * c`, and the one starting
  from `(0, 1)` is nonnegative when `1 ≤ b` and `4 ≤ b * c`.
* `TauCeti.strictMono_rankTwoDenom_second_odd`: the odd terms of the integer solution starting
  from `(0, 1)` are strictly increasing when `4 ≤ b * c`.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras I: Foundations*, Journal of the American
  Mathematical Society 15 (2002), Theorem 6.1, for the periodicity when `b * c ≤ 3`.
* S. Fomin and A. Zelevinsky, *Cluster algebras II: Finite type classification*,
  Inventiones Mathematicae 154 (2003), §5.
-/

public section

namespace TauCeti

section CommRing

variable {R : Type*} [CommRing R]

/-- The recurrence `d_{n+2} = (if Even n then b else c) * d_{n+1} - d_n` with initial values `x₀`
and `x₁`. Let `b` and `c` be positive integers with `4 ≤ b * c`, and mutate a cluster seed
alternately in two directions `i, j, i, …`, where its exchange matrix `B` has `|B j i| = b` and
`|B i j| = c`. Then the `i`- and `j`-coordinates of the denominator vectors of the new variables are
the solutions of this recurrence starting from `(1, c)` and from `(0, 1)`. -/
def rankTwoDenom (b c x₀ x₁ : R) : ℕ → R
  | 0 => x₀
  | 1 => x₁
  | n + 2 =>
    (if Even n then b else c) * rankTwoDenom b c x₀ x₁ (n + 1) - rankTwoDenom b c x₀ x₁ n

/-- The initial value `x₀` of the alternating recurrence. -/
@[simp]
theorem rankTwoDenom_zero (b c x₀ x₁ : R) : rankTwoDenom b c x₀ x₁ 0 = x₀ :=
  (rfl)

/-- The initial value `x₁` of the alternating recurrence. -/
@[simp]
theorem rankTwoDenom_one (b c x₀ x₁ : R) : rankTwoDenom b c x₀ x₁ 1 = x₁ :=
  (rfl)

/-- The alternating recurrence satisfied by `rankTwoDenom`. -/
@[simp]
theorem rankTwoDenom_add_two (b c x₀ x₁ : R) (n : ℕ) :
    rankTwoDenom b c x₀ x₁ (n + 2) =
      (if Even n then b else c) * rankTwoDenom b c x₀ x₁ (n + 1) - rankTwoDenom b c x₀ x₁ n :=
  (rfl)

/-- Stepping by four turns the alternating recurrence into a constant-coefficient linear
recurrence with multiplier `b * c - 2`. -/
theorem rankTwoDenom_add_four (b c x₀ x₁ : R) (n : ℕ) :
    rankTwoDenom b c x₀ x₁ (n + 4) =
      (b * c - 2) * rankTwoDenom b c x₀ x₁ (n + 2) - rankTwoDenom b c x₀ x₁ n := by
  by_cases h : Even n <;> simp [rankTwoDenom_add_two, Nat.even_add_one, h] <;> ring

/-- A sequence with the initial values `x₀`, `x₁` satisfying the alternating recurrence is
`rankTwoDenom b c x₀ x₁`. -/
theorem eq_rankTwoDenom {b c x₀ x₁ : R} {f : ℕ → R} (h0 : f 0 = x₀) (h1 : f 1 = x₁)
    (hrec : ∀ n, f (n + 2) = (if Even n then b else c) * f (n + 1) - f n) :
    f = rankTwoDenom b c x₀ x₁ := by
  have key (n : ℕ) :
      f n = rankTwoDenom b c x₀ x₁ n ∧ f (n + 1) = rankTwoDenom b c x₀ x₁ (n + 1) := by
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ n ih => exact ⟨ih.2, by rw [hrec, ih.1, ih.2, rankTwoDenom_add_two]⟩
  exact funext fun n ↦ (key n).1

end CommRing

/-- For integers with `1 ≤ c` and `4 ≤ b * c`, the first coordinate of the rank-two denominator
recurrence, the solution starting from `(1, c)`, stays strictly positive. -/
theorem rankTwoDenom_first_pos {b c : ℤ} (hc : 1 ≤ c) (hbc : 4 ≤ b * c) (n : ℕ) :
    0 < rankTwoDenom b c 1 c n := by
  have _hb : 1 ≤ b := by nlinarith
  have h2 : rankTwoDenom b c 1 c 2 = b * c - 1 := by
    simp [rankTwoDenom]
  have h3 : rankTwoDenom b c 1 c 3 = c * (b * c - 1) - c := by
    simp [rankTwoDenom, Nat.not_even_one]
  have heven := nonneg_and_le_succ_of_linearRec₂ (f := fun m ↦ rankTwoDenom b c 1 c (2 * m))
    (by omega) zero_le_one (by simp only [mul_zero, mul_one, rankTwoDenom_zero, h2]; nlinarith)
    fun m ↦ rankTwoDenom_add_four b c 1 c (2 * m)
  have hodd := nonneg_and_le_succ_of_linearRec₂ (f := fun m ↦ rankTwoDenom b c 1 c (2 * m + 1))
    (by omega) (by simp; omega)
    (by simp only [mul_zero, zero_add, mul_one, rankTwoDenom_one, h3]; nlinarith)
    fun m ↦ rankTwoDenom_add_four b c 1 c (2 * m + 1)
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact zero_lt_one.trans_le
      ((monotone_nat_of_le_succ fun m ↦ (heven m).2) (Nat.zero_le m))
  · exact (show (0 : ℤ) < c by omega).trans_le
      ((monotone_nat_of_le_succ fun m ↦ (hodd m).2) (Nat.zero_le m))

/-- For integers with `4 ≤ b * c`, the odd subsequence of the second denominator coordinate, the
solution starting from `(0, 1)`, is strictly increasing. -/
theorem strictMono_rankTwoDenom_second_odd {b c : ℤ} (hbc : 4 ≤ b * c) :
    StrictMono fun m ↦ rankTwoDenom b c 0 1 (2 * m + 1) := by
  have h3 : rankTwoDenom b c 0 1 3 = c * b - 1 := by
    simp [rankTwoDenom, Nat.not_even_one]
  have hstep := nonneg_and_lt_succ_of_linearRec₂
    (f := fun m ↦ rankTwoDenom b c 0 1 (2 * m + 1))
    (k := b * c - 2) (by omega) (by simp)
    (by simp only [mul_zero, zero_add, mul_one, rankTwoDenom_one, h3]; linarith)
    fun m ↦ rankTwoDenom_add_four b c 0 1 (2 * m + 1)
  exact strictMono_nat_of_lt_succ fun m ↦ (hstep m).2

/-- For integers with `1 ≤ b` and `4 ≤ b * c`, the second coordinate of the rank-two denominator
recurrence, the solution starting from `(0, 1)`, stays nonnegative. -/
theorem rankTwoDenom_second_nonneg {b c : ℤ} (hb : 1 ≤ b) (hbc : 4 ≤ b * c)
    (n : ℕ) : 0 ≤ rankTwoDenom b c 0 1 n := by
  have h2 : rankTwoDenom b c 0 1 2 = b := by
    simp [rankTwoDenom]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact (nonneg_and_le_succ_of_linearRec₂ (f := fun m ↦ rankTwoDenom b c 0 1 (2 * m))
      (k := b * c - 2) (by omega) (by simp)
      (by simp only [mul_zero, mul_one, rankTwoDenom_zero, h2]; omega)
      (fun m ↦ rankTwoDenom_add_four b c 0 1 (2 * m)) m).1
  · exact zero_le_one.trans
      ((strictMono_rankTwoDenom_second_odd hbc).monotone (Nat.zero_le m))

end TauCeti
