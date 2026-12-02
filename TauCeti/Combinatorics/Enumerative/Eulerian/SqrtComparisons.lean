/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.Combinatorics.Enumerative.Eulerian
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum.NatSqrt
import TauCeti.Analysis.Real.Sqrt

/-!
# Square-root comparisons between Eulerian numbers

Write `Aⱼ = A(n, j)` for the descent-indexed Eulerian numbers `TauCeti.eulerianNumber n j`. In
their exclusion of exterior-power realizations of an Eulerian row, Lawrence and Sawin bound sums
of occupancy ratios by expressions in `A₁, A₃, A₄, A₅` and `n!` and compare them with `A₂` or
`A₁²`, using these comparisons without proof. This file proves those that involve square roots:

* `n ≥ 11`: `2 A₁ + √(48 A₃ A₁ / 11) + 1 + 48 A₃ / (11 A₁) + √(96 A₅ / (11 A₁)) + 1 < A₂`;
* `n ≥ 4`: `√(36 A₃ A₁ / 11) + 1 + 36 A₃ / (11 A₁) + √(72 A₅ / (11 A₁)) + 1 < A₂` and
  `√(48 A₃ A₁ / 11) + 1 + √(96 A₅ / (11 A₁)) + 1 < A₂`;
* `n ≥ 5`: `2 A₁ + 3 + √(96 A₅ / (11 A₁)) + 1 < A₂` and `√(2 A₄) + 1 ≤ A₁² / (48 (n - 1))`;
* `6 ≤ n ≤ 21`: `2 A₁ + √(2 n!) + 1 + 2 (√(2 n!) + 1)² / A₁² + √(96 A₅ / (11 A₁)) + 1 < A₂`.

All quotients and square roots are taken in `ℝ`, and each range is sharp. The source uses the
second and third items for `5 ≤ n ≤ 10`, the fourth for `n = 5` and for `5 ≤ n ≤ 10`
respectively, and the last for `6 ≤ n ≤ 19`.

## Main results

* `TauCeti.two_mul_eulerianNumber_one_right_add_sqrt_add_div_add_sqrt_lt_eulerianNumber_two_right`
  — the comparison for `n ≥ 11`.
* `TauCeti.sqrt_mul_eulerianNumber_three_right_add_div_add_sqrt_lt_eulerianNumber_two_right`,
  `TauCeti.sqrt_mul_eulerianNumber_three_right_add_sqrt_lt_eulerianNumber_two_right`
  — the comparisons for `n ≥ 4`.
* `TauCeti.two_mul_eulerianNumber_one_right_add_sqrt_lt_eulerianNumber_two_right`,
  `TauCeti.sqrt_two_mul_eulerianNumber_four_right_add_one_le_sq_eulerianNumber_one_right_div`
  — the comparisons for `n ≥ 5`.
* `TauCeti.two_mul_eulerianNumber_one_right_add_sqrt_factorial_add_sqrt_lt_eulerianNumber_two_right`
  — the comparison with `√(2 n!)` for `6 ≤ n ≤ 21`.

## Implementation notes

For small `n` each comparison is an inequality between explicit numbers. The private function
`eulerianRow` computes a row of Eulerian numbers by the recurrence
`TauCeti.eulerianNumber_succ_succ`, and each square root `√x` is bounded above by
`Nat.sqrt ⌊x⌋₊ + 1` (`Real.real_sqrt_lt_nat_sqrt_floor_add_one`). For large `n` the comparisons
follow from `A₁ = 2ⁿ - n - 1`, the bounds `Aⱼ ≤ (j + 1)ⁿ` and `3ⁿ ≤ (n + 1) 2ⁿ + A₂`, and
inequalities between powers.

## References

* Brian Lawrence and Will Sawin, *The Shafarevich conjecture for hypersurfaces in abelian
  varieties*, Annals of Mathematics 202 (2025), Appendix B, Lemmas B.11–B.18.
-/
public section

namespace TauCeti

/-! ### Evaluating rows of Eulerian numbers -/

/-- The row `[A(n, 0), A(n, 1), …]` of Eulerian numbers, computed by the recurrence
`A(n + 1, q + 1) = (q + 2) A(n, q + 1) + (n - q) A(n, q)`. -/
private def eulerianRow : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => (List.range (n + 1)).map fun q =>
      match q with
      | 0 => 1
      | q + 1 => (q + 2) * (eulerianRow n).getD (q + 1) 0 + (n - q) * (eulerianRow n).getD q 0

private theorem getD_eulerianRow (n q : ℕ) : (eulerianRow n).getD q 0 = eulerianNumber n q := by
  induction n generalizing q with
  | zero =>
    cases q with
    | zero => simp [eulerianRow]
    | succ q => simp [eulerianRow, eulerianNumber_eq_zero_of_sub_one_lt]
  | succ n ih =>
    rw [eulerianRow, List.getD_eq_getElem?_getD, List.getElem?_map]
    rcases lt_or_ge q (n + 1) with hq | hq
    · rw [List.getElem?_range hq]
      cases q with
      | zero => simp
      | succ q => simp [-List.getD_eq_getElem?_getD, ih, eulerianNumber_succ_succ]
    · rw [List.getElem?_eq_none (by simpa using hq),
        eulerianNumber_eq_zero_of_le (Nat.succ_pos n) hq]
      rfl

/-! ### The comparison for `n ≥ 11` -/

/-- `8 (n + 1) ≤ 2ⁿ` for `n ≥ 6`. -/
private theorem eight_mul_add_one_le_two_pow {n : ℕ} (hn : 6 ≤ n) : 8 * (n + 1) ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m _ ih => rw [pow_succ]; omega

/-- `7 · 2ⁿ ≤ 8 A(n, 1)` for `n ≥ 6`. -/
private theorem seven_mul_two_pow_le_eight_mul_eulerianNumber_one_right {n : ℕ} (hn : 6 ≤ n) :
    7 * 2 ^ n ≤ 8 * eulerianNumber n 1 := by
  have h8 := eight_mul_add_one_le_two_pow hn
  have := Nat.lt_two_pow_self (n := n)
  rw [eulerianNumber_one_right]
  omega

/-- The comparison for `n ≥ 11` with the Eulerian numbers replaced by real bounds on them: here
`X = 2ⁿ` and `Y = 3ⁿ`. -/
private theorem sqrt_add_div_add_sqrt_lt_of_bounds {n a1 a2 a3 a5 X Y : ℝ} (hn : 0 ≤ n) (hX : 4 ≤ X)
    (ha1 : a1 ≤ X) (ha1' : 7 * X ≤ 8 * a1) (ha2 : Y - (n + 1) * X ≤ a2)
    (ha3 : a3 ≤ X ^ 2) (ha5 : 0 ≤ a5) (ha5' : a5 ≤ X * Y) (h8 : 108 * X ^ 3 ≤ 11 * Y ^ 2)
    (h4 : 10 * Y ≤ X ^ 2) (hY : 3 * (n + 10) * X ≤ Y) :
    2 * a1 + √(48 * a3 * a1 / 11) + 1 + 48 * a3 / (11 * a1) + √(96 * a5 / (11 * a1)) + 1 <
      a2 := by
  have ha1pos : 0 < a1 := by linarith
  have hY0 : 0 ≤ Y := le_trans (by positivity) hY
  -- `48 A₃ A₁ ≤ 48 X³ ≤ (44 / 9) Y²`
  have h31 : a3 * a1 ≤ X ^ 2 * X := mul_le_mul ha3 ha1 ha1pos.le (sq_nonneg X)
  have s1 : √(48 * a3 * a1 / 11) ≤ 2 * Y / 3 := by
    rw [Real.sqrt_le_left (by positivity), div_le_iff₀ (by norm_num)]
    nlinarith
  -- `48 A₃ ≤ 48 X² ≤ 55 X A₁`
  have s2 : 48 * a3 / (11 * a1) ≤ 5 * X := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left ha1' (by linarith : (0 : ℝ) ≤ X)]
  -- `96 A₅ ≤ 96 X Y ≤ (48 / 5) X³ ≤ 11 A₁ X²`
  have s3 : √(96 * a5 / (11 * a1)) ≤ X := by
    rw [Real.sqrt_le_left (by linarith), div_le_iff₀ (by positivity)]
    have e1 : X * (10 * Y) ≤ X * X ^ 2 := mul_le_mul_of_nonneg_left h4 (by linarith)
    have e2 : X ^ 2 * (7 * X) ≤ X ^ 2 * (8 * a1) := mul_le_mul_of_nonneg_left ha1' (sq_nonneg X)
    nlinarith
  nlinarith

/-- `108 · 8ⁿ ≤ 11 · 9ⁿ` for `n ≥ 20`. -/
private theorem mul_eight_pow_le_mul_nine_pow {n : ℕ} (hn : 20 ≤ n) :
    108 * 8 ^ n ≤ 11 * 9 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m _ ih => rw [pow_succ, pow_succ]; omega

/-- `10 · 3ⁿ ≤ 4ⁿ` for `n ≥ 9`. -/
private theorem ten_mul_three_pow_le_four_pow {n : ℕ} (hn : 9 ≤ n) : 10 * 3 ^ n ≤ 4 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m _ ih => rw [pow_succ, pow_succ]; omega

/-- `3 (n + 10) 2ⁿ ≤ 3ⁿ` for `n ≥ 20`. -/
private theorem three_mul_add_ten_mul_two_pow_le_three_pow {n : ℕ} (hn : 20 ≤ n) :
    3 * (n + 10) * 2 ^ n ≤ 3 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m _ ih =>
    have h : 6 * (m + 11) * 2 ^ m ≤ 9 * (m + 10) * 2 ^ m := Nat.mul_le_mul_right _ (by omega)
    rw [pow_succ, pow_succ]
    nlinarith

/-- The comparison of
`TauCeti.two_mul_eulerianNumber_one_right_add_sqrt_add_div_add_sqrt_lt_eulerianNumber_two_right`
for `n ≥ 20`. -/
private theorem two_mul_eulerianNumber_one_right_add_sqrt_add_div_add_sqrt_lt_of_twenty_le
    {n : ℕ} (hn : 20 ≤ n) :
    2 * (eulerianNumber n 1 : ℝ) + √(48 * eulerianNumber n 3 * eulerianNumber n 1 / 11) + 1 +
        48 * eulerianNumber n 3 / (11 * eulerianNumber n 1) +
        √(96 * eulerianNumber n 5 / (11 * eulerianNumber n 1)) + 1 <
      eulerianNumber n 2 := by
  have hA1le : (eulerianNumber n 1 : ℝ) ≤ 2 ^ n := by
    exact_mod_cast eulerianNumber_le_add_one_pow n 1
  have hA1ge : 7 * (2 : ℝ) ^ n ≤ 8 * eulerianNumber n 1 := by
    exact_mod_cast seven_mul_two_pow_le_eight_mul_eulerianNumber_one_right (by omega)
  have hA2 : ((2 + 1) ^ n : ℝ) ≤ (n + 1) * 2 ^ n + eulerianNumber n 2 := by
    exact_mod_cast add_one_pow_le_add_eulerianNumber n 2
  have e4 : (2 ^ n) ^ 2 = 4 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have e8 : (2 ^ n) ^ 3 = 8 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have e9 : (3 ^ n) ^ 2 = 9 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hA3 : (eulerianNumber n 3 : ℝ) ≤ ((2 : ℝ) ^ n) ^ 2 := by
    have := eulerianNumber_le_add_one_pow n 3
    rw [show 3 + 1 = 4 from rfl, ← e4] at this
    exact_mod_cast this
  have hA5 : (eulerianNumber n 5 : ℝ) ≤ 2 ^ n * 3 ^ n := by
    have := eulerianNumber_le_add_one_pow n 5
    rw [show 5 + 1 = 2 * 3 from rfl, mul_pow] at this
    exact_mod_cast this
  have hp8 : 108 * ((2 : ℝ) ^ n) ^ 3 ≤ 11 * ((3 : ℝ) ^ n) ^ 2 := by
    have := mul_eight_pow_le_mul_nine_pow (n := n) (by omega)
    rw [← e8, ← e9] at this
    exact_mod_cast this
  have hp4 : 10 * (3 : ℝ) ^ n ≤ ((2 : ℝ) ^ n) ^ 2 := by
    have := ten_mul_three_pow_le_four_pow (n := n) (by omega)
    rw [← e4] at this
    exact_mod_cast this
  have hp3 : 3 * ((n : ℝ) + 10) * 2 ^ n ≤ 3 ^ n := by
    exact_mod_cast three_mul_add_ten_mul_two_pow_le_three_pow (n := n) (by omega)
  refine sqrt_add_div_add_sqrt_lt_of_bounds (n := n) (X := 2 ^ n) (Y := 3 ^ n) (by positivity)
    ?_ hA1le hA1ge (by norm_num at hA2; linarith) hA3 (by positivity) hA5
    hp8 hp4 hp3
  calc (4 : ℝ) = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (by omega)

/-- `2 A(n, 1) + √(48 A(n, 3) A(n, 1) / 11) + 1 + 48 A(n, 3) / (11 A(n, 1))
+ √(96 A(n, 5) / (11 A(n, 1))) + 1 < A(n, 2)` for `n ≥ 11`. It fails at `n = 10`. -/
theorem two_mul_eulerianNumber_one_right_add_sqrt_add_div_add_sqrt_lt_eulerianNumber_two_right
    {n : ℕ} (hn : 11 ≤ n) :
    2 * (eulerianNumber n 1 : ℝ) + √(48 * eulerianNumber n 3 * eulerianNumber n 1 / 11) + 1 +
        48 * eulerianNumber n 3 / (11 * eulerianNumber n 1) +
        √(96 * eulerianNumber n 5 / (11 * eulerianNumber n 1)) + 1 <
      eulerianNumber n 2 := by
  rcases le_or_gt n 19 with h | h
  · have h1 := Real.real_sqrt_lt_nat_sqrt_floor_add_one
        ((48 * eulerianNumber n 3 * eulerianNumber n 1 : ℝ) / 11)
    have h2 := Real.real_sqrt_lt_nat_sqrt_floor_add_one
        ((96 * eulerianNumber n 5 : ℝ) / (11 * eulerianNumber n 1))
    have key : 2 * (eulerianNumber n 1 : ℝ) +
        ((Nat.sqrt ⌊(48 * eulerianNumber n 3 * eulerianNumber n 1 : ℝ) / 11⌋₊ : ℝ) + 1) + 1 +
        48 * eulerianNumber n 3 / (11 * eulerianNumber n 1) +
        ((Nat.sqrt ⌊(96 * eulerianNumber n 5 : ℝ) / (11 * eulerianNumber n 1)⌋₊ : ℝ) + 1) +
        1 ≤ eulerianNumber n 2 := by
      interval_cases n <;> norm_num [← getD_eulerianRow, eulerianRow]
    linarith
  · exact two_mul_eulerianNumber_one_right_add_sqrt_add_div_add_sqrt_lt_of_twenty_le h

/-! ### Consequences of the comparison for `n ≥ 11` -/

/-- `√(36 A(n, 3) A(n, 1) / 11) + 1 + 36 A(n, 3) / (11 A(n, 1)) + √(72 A(n, 5) / (11 A(n, 1)))
+ 1 < A(n, 2)` for `n ≥ 4`. It fails at `n = 3`. -/
theorem sqrt_mul_eulerianNumber_three_right_add_div_add_sqrt_lt_eulerianNumber_two_right
    {n : ℕ} (hn : 4 ≤ n) :
    √(36 * eulerianNumber n 3 * eulerianNumber n 1 / 11) + 1 +
        36 * eulerianNumber n 3 / (11 * eulerianNumber n 1) +
        √(72 * eulerianNumber n 5 / (11 * eulerianNumber n 1)) + 1 <
      eulerianNumber n 2 := by
  rcases le_or_gt n 10 with h | h
  · have h1 := Real.real_sqrt_lt_nat_sqrt_floor_add_one
        ((36 * eulerianNumber n 3 * eulerianNumber n 1 : ℝ) / 11)
    have h2 := Real.real_sqrt_lt_nat_sqrt_floor_add_one
        ((72 * eulerianNumber n 5 : ℝ) / (11 * eulerianNumber n 1))
    have key :
        ((Nat.sqrt ⌊(36 * eulerianNumber n 3 * eulerianNumber n 1 : ℝ) / 11⌋₊ : ℝ) + 1) + 1 +
          36 * eulerianNumber n 3 / (11 * eulerianNumber n 1) +
          ((Nat.sqrt ⌊(72 * eulerianNumber n 5 : ℝ) / (11 * eulerianNumber n 1)⌋₊ : ℝ) + 1) +
          1 ≤ eulerianNumber n 2 := by
      interval_cases n <;> norm_num [← getD_eulerianRow, eulerianRow]
    linarith
  · have key :=
      two_mul_eulerianNumber_one_right_add_sqrt_add_div_add_sqrt_lt_eulerianNumber_two_right h
    have h1 : √(36 * eulerianNumber n 3 * eulerianNumber n 1 / 11) ≤
        √(48 * eulerianNumber n 3 * eulerianNumber n 1 / 11) := by
      gcongr
      norm_num
    have h2 : 36 * (eulerianNumber n 3 : ℝ) / (11 * eulerianNumber n 1) ≤
        48 * eulerianNumber n 3 / (11 * eulerianNumber n 1) := by
      gcongr
      norm_num
    have h3 : √(72 * eulerianNumber n 5 / (11 * eulerianNumber n 1)) ≤
        √(96 * eulerianNumber n 5 / (11 * eulerianNumber n 1)) := by
      gcongr
      norm_num
    linarith

/-- `√(48 A(n, 3) A(n, 1) / 11) + 1 + √(96 A(n, 5) / (11 A(n, 1))) + 1 < A(n, 2)` for `n ≥ 4`.
It fails at `n = 3`. -/
theorem sqrt_mul_eulerianNumber_three_right_add_sqrt_lt_eulerianNumber_two_right
    {n : ℕ} (hn : 4 ≤ n) :
    √(48 * eulerianNumber n 3 * eulerianNumber n 1 / 11) + 1 +
        √(96 * eulerianNumber n 5 / (11 * eulerianNumber n 1)) + 1 <
      eulerianNumber n 2 := by
  rcases le_or_gt n 10 with h | h
  · have h1 := Real.real_sqrt_lt_nat_sqrt_floor_add_one
        ((48 * eulerianNumber n 3 * eulerianNumber n 1 : ℝ) / 11)
    have h2 := Real.real_sqrt_lt_nat_sqrt_floor_add_one
        ((96 * eulerianNumber n 5 : ℝ) / (11 * eulerianNumber n 1))
    have key :
        ((Nat.sqrt ⌊(48 * eulerianNumber n 3 * eulerianNumber n 1 : ℝ) / 11⌋₊ : ℝ) + 1) + 1 +
          ((Nat.sqrt ⌊(96 * eulerianNumber n 5 : ℝ) / (11 * eulerianNumber n 1)⌋₊ : ℝ) + 1) +
          1 ≤ eulerianNumber n 2 := by
      interval_cases n <;> norm_num [← getD_eulerianRow, eulerianRow]
    linarith
  · have key :=
      two_mul_eulerianNumber_one_right_add_sqrt_add_div_add_sqrt_lt_eulerianNumber_two_right h
    have h2 : (0 : ℝ) ≤ 48 * eulerianNumber n 3 / (11 * eulerianNumber n 1) := by positivity
    linarith

/-- `2 A(n, 1) + 3 + √(96 A(n, 5) / (11 A(n, 1))) + 1 < A(n, 2)` for `n ≥ 5`. It fails at
`n = 4`. -/
theorem two_mul_eulerianNumber_one_right_add_sqrt_lt_eulerianNumber_two_right
    {n : ℕ} (hn : 5 ≤ n) :
    2 * (eulerianNumber n 1 : ℝ) + 3 + √(96 * eulerianNumber n 5 / (11 * eulerianNumber n 1)) +
        1 < eulerianNumber n 2 := by
  rcases le_or_gt n 10 with h | h
  · have h1 := Real.real_sqrt_lt_nat_sqrt_floor_add_one
        ((96 * eulerianNumber n 5 : ℝ) / (11 * eulerianNumber n 1))
    have key : 2 * (eulerianNumber n 1 : ℝ) + 3 +
        ((Nat.sqrt ⌊(96 * eulerianNumber n 5 : ℝ) / (11 * eulerianNumber n 1)⌋₊ : ℝ) + 1) +
        1 ≤ eulerianNumber n 2 := by
      interval_cases n <;> norm_num [← getD_eulerianRow, eulerianRow]
    linarith
  · have key :=
      two_mul_eulerianNumber_one_right_add_sqrt_add_div_add_sqrt_lt_eulerianNumber_two_right h
    have h1 : (1 : ℝ) ≤ eulerianNumber n 1 := by
      exact_mod_cast eulerianNumber_pos_of_lt (by omega : 1 < n)
    have h3 : (1 : ℝ) ≤ eulerianNumber n 3 := by
      exact_mod_cast eulerianNumber_pos_of_lt (by omega : 3 < n)
    -- `48 A₃ A₁ / 11 ≥ 4`, so its square root is at least `2`.
    have h4 : 2 ≤ √(48 * eulerianNumber n 3 * eulerianNumber n 1 / 11) := by
      rw [Real.le_sqrt' (by norm_num), le_div_iff₀ (by norm_num)]
      nlinarith
    have h5 : (0 : ℝ) ≤ 48 * eulerianNumber n 3 / (11 * eulerianNumber n 1) := by positivity
    linarith

/-! ### Comparisons involving `A(n, 4)` and `n!` -/

/-- `75497472 m² 5ᵐ⁺¹ ≤ 2401 · 16ᵐ⁺¹` for `m ≥ 13`. -/
private theorem mul_sq_mul_five_pow_le_mul_sixteen_pow {m : ℕ} (hm : 13 ≤ m) :
    75497472 * m ^ 2 * 5 ^ (m + 1) ≤ 2401 * 16 ^ (m + 1) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h : 5 * (m + 1) ^ 2 ≤ 16 * m ^ 2 := by nlinarith
    calc 75497472 * (m + 1) ^ 2 * 5 ^ (m + 1 + 1)
        = 75497472 * 5 ^ (m + 1) * (5 * (m + 1) ^ 2) := by ring
      _ ≤ 75497472 * 5 ^ (m + 1) * (16 * m ^ 2) := Nat.mul_le_mul_left _ h
      _ = 16 * (75497472 * m ^ 2 * 5 ^ (m + 1)) := by ring
      _ ≤ 16 * (2401 * 16 ^ (m + 1)) := Nat.mul_le_mul_left _ ih
      _ = 2401 * 16 ^ (m + 1 + 1) := by ring

/-- The comparison `√(2 A₄) + 1 ≤ A₁² / (48 (n - 1))` with the Eulerian numbers replaced by
real bounds on them: here `m = n - 1`, `X = 2ⁿ` and `F = 5ⁿ`. -/
private theorem sqrt_le_div_of_bounds {m a1 a4 X F : ℝ} (hm : 0 < m) (hX : 0 ≤ X)
    (ha1 : 7 * X ≤ 8 * a1) (ha4 : 1 ≤ a4) (ha4' : a4 ≤ F)
    (h : 75497472 * m ^ 2 * F ≤ 2401 * X ^ 4) :
    √(2 * a4) + 1 ≤ a1 ^ 2 / (48 * m) := by
  set Z := a1 ^ 2 / (48 * m) with hZ
  have hZ0 : 0 ≤ Z := by positivity
  -- `(7 X)² ≤ (8 A₁)²`, hence `2401 X⁴ ≤ 4096 A₁⁴`.
  have hsq : (7 * X) ^ 2 ≤ (8 * a1) ^ 2 := pow_le_pow_left₀ (by positivity) ha1 2
  have h4 : ((7 * X) ^ 2) ^ 2 ≤ ((8 * a1) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hsq 2
  have hZ2 : 8 * a4 ≤ Z ^ 2 := by
    rw [hZ, div_pow, le_div_iff₀ (by positivity)]
    nlinarith
  have hsqrt : √(2 * a4) ≤ Z / 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  nlinarith

/-- `√(2 A(n, 4)) + 1 ≤ A(n, 1)² / (48 (n - 1))` for `n ≥ 5`. It fails at `n = 4`, and equality
nearly holds at `n = 7`, where the right side is `50` and the left side is about `49.81`. -/
theorem sqrt_two_mul_eulerianNumber_four_right_add_one_le_sq_eulerianNumber_one_right_div
    {n : ℕ} (hn : 5 ≤ n) :
    √(2 * eulerianNumber n 4) + 1 ≤ (eulerianNumber n 1 : ℝ) ^ 2 / (48 * ((n : ℝ) - 1)) := by
  rcases le_or_gt n 13 with h | h
  · have h1 := Real.real_sqrt_lt_nat_sqrt_succ (a := 2 * eulerianNumber n 4)
    push_cast at h1
    have key : ((Nat.sqrt (2 * eulerianNumber n 4) : ℝ) + 1) + 1 ≤
        (eulerianNumber n 1 : ℝ) ^ 2 / (48 * ((n : ℝ) - 1)) := by
      interval_cases n <;> norm_num [← getD_eulerianRow, eulerianRow]
    linarith
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hA1ge : 7 * (2 : ℝ) ^ (m + 1) ≤ 8 * eulerianNumber (m + 1) 1 := by
      exact_mod_cast seven_mul_two_pow_le_eight_mul_eulerianNumber_one_right (by omega)
    have hA4 : (1 : ℝ) ≤ eulerianNumber (m + 1) 4 := by
      exact_mod_cast eulerianNumber_pos_of_lt (by omega : 4 < m + 1)
    have hA4' : (eulerianNumber (m + 1) 4 : ℝ) ≤ 5 ^ (m + 1) := by
      exact_mod_cast eulerianNumber_le_add_one_pow (m + 1) 4
    have hp : 75497472 * (m : ℝ) ^ 2 * 5 ^ (m + 1) ≤ 2401 * ((2 : ℝ) ^ (m + 1)) ^ 4 := by
      have := mul_sq_mul_five_pow_le_mul_sixteen_pow (m := m) (by omega)
      rw [show (16 : ℕ) ^ (m + 1) = (2 ^ (m + 1)) ^ 4 by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num] at this
      exact_mod_cast this
    have e : ((m + 1 : ℕ) : ℝ) - 1 = m := by push_cast; ring
    rw [e]
    exact sqrt_le_div_of_bounds (by exact_mod_cast (by omega : 0 < m)) (by positivity) hA1ge hA4
      hA4' hp

/-- `2 A(n, 1) + √(2 n!) + 1 + 2 (√(2 n!) + 1)² / A(n, 1)² + √(96 A(n, 5) / (11 A(n, 1))) + 1
< A(n, 2)` for `6 ≤ n ≤ 21`. It fails at `n = 5` and at `n = 22`. -/
theorem two_mul_eulerianNumber_one_right_add_sqrt_factorial_add_sqrt_lt_eulerianNumber_two_right
    {n : ℕ} (hn : 6 ≤ n) (hn' : n ≤ 21) :
    2 * (eulerianNumber n 1 : ℝ) + √(2 * n.factorial) + 1 +
        2 * (√(2 * n.factorial) + 1) ^ 2 / (eulerianNumber n 1 : ℝ) ^ 2 +
        √(96 * eulerianNumber n 5 / (11 * eulerianNumber n 1)) + 1 <
      eulerianNumber n 2 := by
  have h1 := Real.real_sqrt_lt_nat_sqrt_succ (a := 2 * n.factorial)
  have h2 := Real.real_sqrt_lt_nat_sqrt_floor_add_one
      ((96 * eulerianNumber n 5 : ℝ) / (11 * eulerianNumber n 1))
  push_cast at h1
  have h3 : 2 * (√(2 * n.factorial) + 1) ^ 2 / (eulerianNumber n 1 : ℝ) ^ 2 ≤
      2 * ((Nat.sqrt (2 * n.factorial) : ℝ) + 2) ^ 2 / (eulerianNumber n 1 : ℝ) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ √(2 * (n.factorial : ℝ)) + 1)
      (by linarith : √(2 * (n.factorial : ℝ)) + 1 ≤ (Nat.sqrt (2 * n.factorial) : ℝ) + 2) 2
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have key : 2 * (eulerianNumber n 1 : ℝ) + ((Nat.sqrt (2 * n.factorial) : ℝ) + 1) + 1 +
      2 * ((Nat.sqrt (2 * n.factorial) : ℝ) + 2) ^ 2 / (eulerianNumber n 1 : ℝ) ^ 2 +
      ((Nat.sqrt ⌊(96 * eulerianNumber n 5 : ℝ) / (11 * eulerianNumber n 1)⌋₊ : ℝ) + 1) +
      1 ≤ eulerianNumber n 2 := by
    interval_cases n <;> norm_num [← getD_eulerianRow, eulerianRow]
  linarith

end TauCeti
