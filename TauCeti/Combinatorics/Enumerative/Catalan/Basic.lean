/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Finset.Range

/-!
# Recurrences of the Catalan numbers

Mathlib defines `catalan` by the convolution recurrence and proves
`(n + 1) * catalan n = Nat.centralBinom n`. Combined with the ratio recurrence of the central
binomial coefficients, this gives the first-order recurrence
`(n + 2) * catalan (n + 1) = 2 * (2 * n + 1) * catalan n`. This is the form in which Catalan
numbers arise as solutions of linear moment recurrences, such as the even moments of the
semicircle law.

The signed Catalan numbers `(-1)^k C_k` satisfy the Catalan recurrence up to a sign:
`∑_{i ≤ k} (-1)^i C_i (-1)^(k-i) C_(k-i) = (-1)^k C_(k+1)`. This is the recurrence satisfied by
the Möbius function `μ(0̂, 1̂)` of the lattice of noncrossing partitions.

## Main results

* `Nat.catalan_le_four_pow` — the exponential bound `Cₙ ≤ 4ⁿ`.
* `Nat.catalan_mul_factorial_mul_factorial` — the factorial form `Cₙ (n + 1)! n! = (2n)!`.
* `Nat.add_two_mul_catalan_succ` — the first-order recurrence `(n + 2) Cₙ₊₁ = 2 (2n + 1) Cₙ`.
* `Nat.add_two_mul_centralBinom_add_two` — the central binomial coefficient two steps up:
  `(n + 2) * centralBinom (n + 2) = 4 (2n + 1) (2n + 3) Cₙ`.
* `Nat.catalan_pos`, `Nat.catalan_lt_catalan_succ`, `Nat.catalan_succ_lt_four_mul`,
  `Nat.monotone_catalan`, `Nat.self_le_catalan` — growth of the Catalan numbers read off from
  the first-order recurrence: `0 < Cₙ`, `Cₙ < Cₙ₊₁ < 4 Cₙ` for `0 < n`, and `n ≤ Cₙ`.
* `Nat.catalan_four` — the value `C₄ = 14`.
* `Nat.catalan_add_mul_prod_range` — the iterated recurrence in a field:
  `C_(α + j) (α + 1) ⋯ (α + j + 1) = (2α choose α) · 4 ^ j · (α + 1/2) ⋯ (α + j - 1/2)`.
* `Nat.mul_add_one_le_centralBinom_iff` — `n (r + 1) ≤ (2r choose r) ↔ n ≤ Cᵣ`.
* `TauCeti.sum_range_neg_one_pow_mul_catalan` — the convolution of the signed Catalan numbers.
-/

public section

namespace Nat

/-- The Catalan numbers have exponential growth bounded by `4 ^ n`. -/
theorem catalan_le_four_pow (n : ℕ) : catalan n ≤ 4 ^ n := by
  calc
    catalan n ≤ n.centralBinom := by
      rw [catalan_eq_centralBinom_div]
      exact Nat.div_le_self _ _
    _ ≤ 4 ^ n := centralBinom_le_four_pow n

/-- The Catalan numbers as a quotient of factorials, `Cₙ = (2n)! / ((n + 1)! n!)`, stated without
the division. -/
theorem catalan_mul_factorial_mul_factorial (n : ℕ) :
    catalan n * (n + 1).factorial * n.factorial = (2 * n).factorial := by
  rw [two_mul, ← add_choose_mul_factorial_mul_factorial n n, ← two_mul,
    ← centralBinom_eq_two_mul_choose, ← succ_mul_catalan_eq_centralBinom, factorial_succ]
  ring

/-- The first-order recurrence `(n + 2) Cₙ₊₁ = 2 (2n + 1) Cₙ` of the Catalan numbers. -/
theorem add_two_mul_catalan_succ (n : ℕ) :
    (n + 2) * catalan (n + 1) = 2 * (2 * n + 1) * catalan n := by
  apply Nat.eq_of_mul_eq_mul_left n.succ_pos
  calc
    (n + 1) * ((n + 2) * catalan (n + 1)) = (n + 1) * (n + 1).centralBinom := by
      rw [← succ_mul_catalan_eq_centralBinom]
    _ = 2 * (2 * n + 1) * n.centralBinom := Nat.succ_mul_centralBinom_succ n
    _ = (n + 1) * (2 * (2 * n + 1) * catalan n) := by
      rw [← succ_mul_catalan_eq_centralBinom]
      ring

/-- The central binomial coefficient at `n + 2` in terms of the Catalan number `Cₙ`:
`(n + 2) * centralBinom (n + 2) = 4 (2n + 1) (2n + 3) Cₙ`. -/
theorem add_two_mul_centralBinom_add_two (n : ℕ) :
    (n + 2) * centralBinom (n + 2) = 4 * ((2 * n + 1) * (2 * n + 3) * catalan n) := by
  rw [succ_mul_centralBinom_succ, ← succ_mul_catalan_eq_centralBinom, add_assoc,
    one_add_one_eq_two, add_two_mul_catalan_succ]
  ring

/-- The fourth Catalan number: `C₄ = 14`. -/
theorem catalan_four : catalan 4 = 14 := by
  have h : 5 * catalan 4 = 70 := by simpa [catalan_three] using add_two_mul_catalan_succ 3
  omega

/-- The Catalan numbers are positive. -/
theorem catalan_pos (n : ℕ) : 0 < catalan n :=
  Nat.pos_of_ne_zero fun h => centralBinom_ne_zero n <| by
    rw [← succ_mul_catalan_eq_centralBinom, h, mul_zero]

/-- From index one on, the Catalan numbers increase strictly: `Cₙ < Cₙ₊₁` for `0 < n`. -/
theorem catalan_lt_catalan_succ {n : ℕ} (hn : 0 < n) : catalan n < catalan (n + 1) := by
  have h := add_two_mul_catalan_succ n
  have hc := catalan_pos n
  nlinarith

/-- Consecutive Catalan numbers grow by a factor less than four: `Cₙ₊₁ < 4 Cₙ`. -/
theorem catalan_succ_lt_four_mul (n : ℕ) : catalan (n + 1) < 4 * catalan n := by
  have h := add_two_mul_catalan_succ n
  have hc := catalan_pos n
  nlinarith

/-- The Catalan numbers are monotone; `C₀ = C₁ = 1` is the only repetition. -/
theorem monotone_catalan : Monotone catalan := by
  refine monotone_nat_of_le_succ fun n => ?_
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [catalan_zero, catalan_one]
  · exact (catalan_lt_catalan_succ hn).le

/-- The Catalan numbers dominate their index: `n ≤ Cₙ`. -/
theorem self_le_catalan (n : ℕ) : n ≤ catalan n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [catalan_one]
    · exact ih.trans_lt (catalan_lt_catalan_succ hn)

/-- The inequality `n (r + 1) ≤ (2r choose r)` says exactly that `n ≤ Cᵣ`, by
`(r + 1) Cᵣ = (2r choose r)`. -/
theorem mul_add_one_le_centralBinom_iff {n r : ℕ} :
    n * (r + 1) ≤ r.centralBinom ↔ n ≤ catalan r := by
  rw [← succ_mul_catalan_eq_centralBinom, mul_comm (r + 1)]
  exact Nat.mul_le_mul_right_iff r.succ_pos

/-- The first-order recurrence iterated `j` times, in a field: `C_(α + j) (α + 1) ⋯ (α + j + 1)`
is `(2α choose α) · 4 ^ j · (α + 1/2) ⋯ (α + j - 1/2)`. -/
theorem catalan_add_mul_prod_range {K : Type*} [Field K] [NeZero (2 : K)] (α j : ℕ) :
    (catalan (α + j) : K) * ∏ m ∈ Finset.range (j + 1), ((α : K) + ((m : K) + 1)) =
      α.centralBinom * 4 ^ j * ∏ m ∈ Finset.range j, ((α : K) + ((m : K) + 1 / 2)) := by
  have hrec (k : ℕ) : ((k : K) + 2) * catalan (k + 1) = 4 * ((k : K) + 1 / 2) * catalan k := by
    have h := congrArg (Nat.cast : ℕ → K) (add_two_mul_catalan_succ k)
    have h2 : (2 : K) * 2⁻¹ = 1 := mul_inv_cancel₀ two_ne_zero
    push_cast at h
    linear_combination h - 2 * catalan k * h2
  have h := TauCeti.prod_range_mul_eq_prod_range_mul (a := fun k : ℕ ↦ (k : K) + 2)
    (b := fun k : ℕ ↦ 4 * ((k : K) + 1 / 2)) (t := fun k ↦ (catalan k : K)) α j
    fun k _ _ ↦ hrec k
  have hA : ∏ i ∈ Finset.range j, ((↑(α + i) : K) + 2) =
      ∏ m ∈ Finset.range j, ((α : K) + ((↑(m + 1) : K) + 1)) :=
    Finset.prod_congr rfl fun _ _ ↦ by push_cast; ring
  have hB : ∏ i ∈ Finset.range j, 4 * ((↑(α + i) : K) + 1 / 2) =
      4 ^ j * ∏ m ∈ Finset.range j, ((α : K) + ((m : K) + 1 / 2)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    exact congrArg _ (Finset.prod_congr rfl fun _ _ ↦ by push_cast; ring)
  rw [hA, hB] at h
  rw [Finset.prod_range_succ', ← succ_mul_catalan_eq_centralBinom, Nat.cast_mul, Nat.cast_succ,
    Nat.cast_zero]
  linear_combination ((α : K) + 1) * h

end Nat

open Finset

namespace TauCeti

/-- The convolution of the signed Catalan numbers:
`∑_{i ≤ k} (-1)^i C_i (-1)^(k-i) C_(k-i) = (-1)^k C_(k+1)`. -/
theorem sum_range_neg_one_pow_mul_catalan {R : Type*} [CommRing R] (k : ℕ) :
    ∑ i ∈ range (k + 1), (-1 : R) ^ i * catalan i * ((-1) ^ (k - i) * catalan (k - i)) =
      (-1) ^ k * catalan (k + 1) := by
  rw [catalan_succ, ← sum_range fun i => catalan i * catalan (k - i), Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [← Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (mem_range.1 hi)), pow_add, Nat.add_sub_cancel_left]
  push_cast
  ring

end TauCeti
