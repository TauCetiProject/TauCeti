/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.ENat.Monoid
import TauCeti.Algebra.Order.Floor.BigOperators

/-!
# Ceiling division lemmas

This file provides arithmetic lemmas about ceiling division `⌈/⌉` on natural numbers: an affine
inequality in the extended natural numbers rewritten as a ceiling-division bound, the value of a
ceiling division after subtracting a residue smaller than the divisor, and Hermite's identity.

## Main results

* `ENat.natCast_le_nsmul_add_iff_ceilDiv_le` rewrites an affine inequality in `ℕ∞`
  using natural-number ceiling division.
* `Nat.le_ceilDiv_iff_mul_lt` characterizes the lower bounds of a ceiling division.
* `Nat.div_lt_ceilDiv_iff` characterizes when the floor quotient is strictly below the ceiling
  quotient.
* `Nat.ceilDiv_eq_iff`: characterization of `a ⌈/⌉ b = c` for `0 < b`.
* `Nat.ceilDiv_mul_sub_lt`: `(a ⌈/⌉ b) * b - a < b` for `0 < b`.
* `Nat.ceilDiv_sub_div_mem_Ico`: in an ordered field, `a ⌈/⌉ b` exceeds `a / b` by an amount in
  `[0, 1)`.
* `Nat.add_ceilDiv_le`: ceiling division is subadditive in the numerator.
* `Nat.mul_add_one_ceilDiv`: `(m * s + 1) ⌈/⌉ m = s + 1` for `0 < m`.
* `Nat.ceilDiv_mul_sub_of_lt` evaluates a ceiling division after subtracting a residue
  smaller than the divisor.
* `Nat.sum_range_sub_ceilDiv` is Hermite's identity in ceiling-division form:
  `∑ i ∈ Finset.range n, (r - i) ⌈/⌉ n = r`.
* `Nat.sum_range_add_mul_div` is Hermite's identity for natural-number floors with a stride `b`
  prime to `n`: `∑ j ∈ Finset.range n, (c + b * j) / n = c + ∑ j ∈ Finset.range n, b * j / n`.
-/

public section

namespace ENat

/-- For `0 < e`, the bound `r ≤ e • a + i` on an extended natural number `a` is the bound
`ceil((r - i) / e) ≤ a`. -/
theorem natCast_le_nsmul_add_iff_ceilDiv_le {e : ℕ} (he : 0 < e) (r i : ℕ) (a : ℕ∞) :
    (r : ℕ∞) ≤ e • a + i ↔ (((r - i) ⌈/⌉ e : ℕ) : ℕ∞) ≤ a := by
  cases a with
  | top => simp [he.ne']
  | coe v =>
      rw [nsmul_eq_mul]
      norm_cast
      rw [ceilDiv_le_iff_le_mul he]
      omega

end ENat

namespace Nat

/-- For `0 < b`, a natural number `c` is at most `⌈a / b⌉` iff `c * b < a + b`. -/
theorem le_ceilDiv_iff_mul_lt {a b c : ℕ} (hb : 0 < b) : c ≤ a ⌈/⌉ b ↔ c * b < a + b := by
  rw [Nat.ceilDiv_eq_add_pred_div, Nat.le_div_iff_mul_le hb]
  omega

/-- The floor quotient is below the ceiling quotient exactly when the divisor is positive
and does not divide the numerator. -/
theorem div_lt_ceilDiv_iff {n j : ℕ} : j / n < j ⌈/⌉ n ↔ 0 < n ∧ ¬n ∣ j := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [← not_le, ceilDiv_le_iff_le_mul hn, Nat.mul_comm n, Nat.dvd_iff_le_div_mul, and_iff_right hn]

/-- For `0 < b`, ceiling division `a ⌈/⌉ b = c` holds iff `a ≤ c * b` and `c * b < a + b`. -/
theorem ceilDiv_eq_iff {a b c : ℕ} (hb : 0 < b) :
    a ⌈/⌉ b = c ↔ a ≤ c * b ∧ c * b < a + b := by
  rw [le_antisymm_iff, ceilDiv_le_iff_le_mul hb, le_ceilDiv_iff_mul_lt hb, mul_comm b c]

/-- For `0 < b`, multiplying the ceiling quotient `a ⌈/⌉ b` by `b` overshoots `a` by less than
`b`. -/
theorem ceilDiv_mul_sub_lt {a b : ℕ} (hb : 0 < b) : (a ⌈/⌉ b) * b - a < b := by
  have := (le_ceilDiv_iff_mul_lt (a := a) hb).1 le_rfl
  omega

/-- In an ordered field, the ceiling quotient `a ⌈/⌉ b` exceeds the quotient `a / b` by an amount
in `[0, 1)`. For `b = 0` both quotients are `0`. -/
theorem ceilDiv_sub_div_mem_Ico {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b : ℕ) : ((a ⌈/⌉ b : ℕ) : K) - a / b ∈ Set.Ico 0 1 := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  have hb' : (0 : K) < b := by exact_mod_cast hb
  have hle : (a : K) ≤ (a ⌈/⌉ b : ℕ) * b := by
    exact_mod_cast (ceilDiv_le_iff_le_mul hb).1 le_rfl |>.trans_eq (Nat.mul_comm _ _)
  have hlt : ((a ⌈/⌉ b : ℕ) : K) * b < a + b := by
    exact_mod_cast (le_ceilDiv_iff_mul_lt hb).1 le_rfl
  rw [Set.mem_Ico, sub_nonneg, sub_lt_iff_lt_add', div_le_iff₀ hb', ← sub_lt_iff_lt_add,
    lt_div_iff₀ hb', sub_mul, one_mul, sub_lt_iff_lt_add]
  exact ⟨hle, hlt⟩

/-- Rounded-up division by `m` is subadditive in the numerator. -/
theorem add_ceilDiv_le (i j m : ℕ) : (i + j) ⌈/⌉ m ≤ i ⌈/⌉ m + j ⌈/⌉ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rw [ceilDiv_le_iff_le_mul hm, mul_add]
  exact add_le_add (le_smul_ceilDiv hm) (le_smul_ceilDiv hm)

/-- For `0 < m`, rounding `(m * s + 1) / m` up gives `s + 1`. -/
theorem mul_add_one_ceilDiv {m : ℕ} (hm : 0 < m) (s : ℕ) : (m * s + 1) ⌈/⌉ m = s + 1 := by
  rw [ceilDiv_eq_iff hm, Nat.add_one_mul, Nat.mul_comm s m]
  omega

/-- For `i < e`, rounding `(e * ρ - i) / e` up gives back `ρ`. -/
theorem ceilDiv_mul_sub_of_lt {e i : ℕ} (hi : i < e) (ρ : ℕ) : (e * ρ - i) ⌈/⌉ e = ρ := by
  rcases ρ with _ | ρ
  · simp
  · rw [Nat.ceilDiv_eq_add_pred_div]
    refine Nat.div_eq_of_lt_le ?_ ?_ <;> rw [Nat.mul_comm] <;> grind

/-- **Hermite's identity** in truncated ceiling-division form: for `0 < n`, the ceilings of
`(r - i) / n` over a complete block `0 ≤ i < n` of shifts add up to `r`. The subtraction is
truncated, so the terms with `r ≤ i` vanish. Compare the floor form `Int.sum_range_add_ediv`. -/
theorem sum_range_sub_ceilDiv (r : ℕ) {n : ℕ} (hn : 0 < n) :
    ∑ i ∈ Finset.range n, (r - i) ⌈/⌉ n = r := by
  -- Each term is the floor `(r + (n - 1 - i)) / n`, also when the subtraction `r - i` truncates.
  have h (i : ℕ) (hi : i < n) : (r - i) ⌈/⌉ n = (r + (n - 1 - i)) / n := by
    rw [Nat.ceilDiv_eq_add_pred_div]
    rcases le_or_gt i r with hir | hir
    · congr 1
      omega
    · rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
  rw [Finset.sum_congr rfl fun i hi ↦ h i (Finset.mem_range.1 hi),
    Finset.sum_range_reflect (fun j ↦ (r + j) / n) n]
  exact_mod_cast Int.sum_range_add_ediv r hn

/-- **Hermite's identity with a stride prime to the modulus.** For `n ≠ 0` and `b` prime to `n`,
the natural-number quotients satisfy `∑_{j<n} (c + b j) / n = c + ∑_{j<n} b j / n`. For `b = 1`
this is the natural-number form of `Int.sum_range_add_ediv`. -/
theorem sum_range_add_mul_div {n b : ℕ} (hn : n ≠ 0) (hb : b.Coprime n) (c : ℕ) :
    ∑ j ∈ Finset.range n, (c + b * j) / n = c + ∑ j ∈ Finset.range n, b * j / n := by
  let : NeZero n := ⟨hn⟩
  have hu : IsUnit ((b : ℤ) : ZMod n) := by
    rw [Int.cast_natCast, ZMod.isUnit_iff_coprime]
    exact hb
  have h := Int.sum_range_add_mul_ediv hu c
  have h₀ := Int.sum_range_add_mul_ediv hu 0
  simp only [zero_add, mul_comm _ (b : ℤ)] at h₀ h
  rw [← h₀] at h
  exact_mod_cast h

end Nat
