/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Basic

/-!
# Lexicographic comparison of binomial intervals

For a fixed bottom entry `d + 1`, the numbers `m.choose (d + 1) + a` with `a < m.choose d` fill
the interval from `m.choose (d + 1)` up to `(m + 1).choose (d + 1)`, by Pascal's rule. These
intervals are disjoint and ordered by `m`, so two such numbers compare as the pairs `(m, a)`
compare lexicographically. This is the step that compares Macaulay expansions term by term.

## Main statements

* `Nat.choose_add_lt_choose_succ_iff`: the number `m.choose (d + 1) + a` is below
  `(m + 1).choose (d + 1)` exactly when `a < m.choose d`.
* `Nat.choose_add_lt_choose_add_iff`: the lexicographic comparison.
* `Nat.eq_and_eq_zero_of_lt_choose`: if `m ≤ d` and `a < m.choose d`, then `m = d` and `a = 0`.
-/

public section

namespace Nat

/-- The number `m.choose (d + 1) + a` is below the next binomial coefficient
`(m + 1).choose (d + 1)` exactly when `a < m.choose d`. -/
theorem choose_add_lt_choose_succ_iff {d m a : ℕ} :
    m.choose (d + 1) + a < (m + 1).choose (d + 1) ↔ a < m.choose d := by
  rw [Nat.choose_succ_succ']
  omega

/-- Numbers of the form `m.choose (d + 1) + a` with `a < m.choose d` compare as the pairs
`(m, a)` compare lexicographically. -/
theorem choose_add_lt_choose_add_iff {d m l a b : ℕ} (ha : a < m.choose d)
    (hb : b < l.choose d) :
    m.choose (d + 1) + a < l.choose (d + 1) + b ↔ m < l ∨ m = l ∧ a < b := by
  have hA := choose_add_lt_choose_succ_iff.mpr ha
  have hB := choose_add_lt_choose_succ_iff.mpr hb
  constructor
  · intro h
    rcases lt_trichotomy m l with hml | rfl | hml
    · exact Or.inl hml
    · exact Or.inr ⟨rfl, by omega⟩
    · have hlm : l + 1 ≤ m := Nat.succ_le_of_lt hml
      have := Nat.choose_le_choose (d + 1) hlm
      omega
  · rintro (hml | ⟨rfl, hab⟩)
    · have hml' : m + 1 ≤ l := Nat.succ_le_of_lt hml
      have := Nat.choose_le_choose (d + 1) hml'
      omega
    · omega

/-- If `m ≤ d` and `a < m.choose d`, then `m = d` and `a = 0`. -/
theorem eq_and_eq_zero_of_lt_choose {d m a : ℕ} (hm : m ≤ d) (ha : a < m.choose d) :
    m = d ∧ a = 0 := by
  rcases hm.lt_or_eq with h | rfl
  · simp [Nat.choose_eq_zero_of_lt h] at ha
  · simpa using ha

end Nat
