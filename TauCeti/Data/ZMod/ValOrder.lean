/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.LinearCombination
import TauCeti.Data.ZMod.Basic

/-!
# Comparing representatives of residues

A congruence `a - b = i - j` in `ZMod n`, for natural numbers `i` and `j`, determines the order of
the representatives `a.val` and `b.val` in `[0, n)` as long as there is no wraparound.

* `ZMod.val_add_eq_val_add_of_sub_eq_sub`: if `i ≤ a.val` and `a.val + j < n`, then the congruence
  is the equality `b.val + i = a.val + j` of natural numbers.
* `ZMod.val_le_val_iff_of_sub_eq_sub`: in that case `b.val ≤ a.val ↔ j ≤ i`.
* `ZMod.val_add_two_mul_mem_Ico_iff`: translation by the half period `2 * M` of `ZMod (4 * M)`
  exchanges the middle half `[M, 3 * M)` of the representatives with its complement.
-/

public section

namespace ZMod

variable {n : ℕ} {a b : ZMod n} {i j : ℕ}

/-- A congruence `a - b = i - j` modulo `n` between residues and natural numbers is an equality of
natural numbers for the representatives of `a` and `b` if `i ≤ a.val` and `a.val + j < n`. -/
theorem val_add_eq_val_add_of_sub_eq_sub (hi : i ≤ a.val) (hj : a.val + j < n)
    (h : a - b = i - j) : b.val + i = a.val + j := by
  have : NeZero n := ⟨by omega⟩
  have hb : b = ((a.val + j - i : ℕ) : ZMod n) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, natCast_zmod_val]
    linear_combination -h
  rw [hb, val_natCast, Nat.mod_eq_of_lt (by omega)]
  omega

/-- If `a - b = i - j` modulo `n` with natural numbers `i ≤ a.val` and `j < n - a.val`, then the
representatives of `b` and `a` are ordered as `j` and `i`. -/
theorem val_le_val_iff_of_sub_eq_sub (hi : i ≤ a.val) (hj : a.val + j < n)
    (h : a - b = i - j) : b.val ≤ a.val ↔ j ≤ i := by
  have := val_add_eq_val_add_of_sub_eq_sub hi hj h
  omega

/-- Translation by the half period `2 * M` of `ZMod (4 * M)` exchanges the residues with
representative in the middle half `[M, 3 * M)` with the others. -/
theorem val_add_two_mul_mem_Ico_iff {M : ℕ} [NeZero (4 * M)] (a : ZMod (4 * M)) :
    (a + ((2 * M : ℕ) : ZMod (4 * M))).val ∈ Set.Ico M (3 * M) ↔ a.val ∉ Set.Ico M (3 * M) := by
  have ha := a.val_lt
  have hM : ((2 * M : ℕ) : ZMod (4 * M)).val = 2 * M := val_natCast_of_lt (by omega)
  have h := val_add_cases a ((2 * M : ℕ) : ZMod (4 * M))
  simp only [Set.mem_Ico]
  omega

end ZMod
