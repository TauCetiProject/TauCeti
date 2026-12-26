/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Rat

import Mathlib.NumberTheory.ADEInequality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The equation `1/a + 1/b + 1/c = 1 + 2/N`

For natural numbers `2 ≤ a ≤ b ≤ c` and `N > 0`, the equation `1/a + 1/b + 1/c = 1 + 2/N` forces
`1/a + 1/b + 1/c > 1`, whose solutions are classified in Mathlib
(`Rat.one_lt_one_div_add_one_div_add_one_div_iff`). The equation is then linear in `N`, so its
solutions are `(a, b, c; N) = (2, 2, c; 2c)`, `(2, 3, 3; 12)`, `(2, 3, 4; 24)` and
`(2, 3, 5; 60)`. These are the stabilizer orders and group orders of the dihedral, tetrahedral,
octahedral and icosahedral groups in the three-orbit case of the pole-orbit equation
(`TauCeti.exists_equiv_cardStabilizerOnOrbit_of_natCard_orbitRel_quotient_eq_three`).

## Main results

* `TauCeti.eq_of_inv_add_inv_add_inv_eq_one_add_two_div`: the solutions of
  `1/a + 1/b + 1/c = 1 + 2/N` with `2 ≤ a ≤ b ≤ c` and `N > 0`.
-/

public section

namespace TauCeti

/-- **The solutions of `1/a + 1/b + 1/c = 1 + 2/N`.** If `2 ≤ a ≤ b ≤ c` are natural numbers,
`N > 0` and `1/a + 1/b + 1/c = 1 + 2/N`, then `(a, b, c; N)` is `(2, 2, c; 2c)`, `(2, 3, 3; 12)`,
`(2, 3, 4; 24)` or `(2, 3, 5; 60)`. -/
theorem eq_of_inv_add_inv_add_inv_eq_one_add_two_div {a b c N : ℕ} (ha : 2 ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) (hN : 0 < N)
    (h : (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ = 1 + 2 / N) :
    a = 2 ∧ b = 2 ∧ N = 2 * c ∨ a = 2 ∧ b = 3 ∧ c = 3 ∧ N = 12 ∨
      a = 2 ∧ b = 3 ∧ c = 4 ∧ N = 24 ∨ a = 2 ∧ b = 3 ∧ c = 5 ∧ N = 60 := by
  -- The equation says `1/a + 1/b + 1/c > 1`, and Mathlib's classification of the solutions of
  -- this inequality bounds `a`, then `b`, then `c`.
  have hbound : a < 3 ∧ (a = 2 → b < 4) ∧ (a = 2 → b = 3 → c < 6) := by
    have H : (1 : ℚ) < 1 / a + 1 / b + 1 / c := by
      rw [one_div, one_div, one_div, h, lt_add_iff_pos_right]
      positivity
    have := (Rat.one_lt_one_div_add_one_div_add_one_div_iff a b c (by omega) hab hbc).1 H
    omega
  obtain rfl : a = 2 := by omega
  have hN' : (N : ℚ) ≠ 0 := by positivity
  -- In each remaining case the equation is linear in `N`.
  obtain rfl | rfl : b = 2 ∨ b = 3 := by have := hbound.2.1 rfl; omega
  · have hc : (c : ℚ) ≠ 0 := by norm_cast; omega
    norm_num at h
    field_simp at h
    refine Or.inl ⟨rfl, rfl, ?_⟩
    rw [← Nat.cast_inj (R := ℚ)]
    push_cast
    linarith
  · have := hbound.2.2 rfl rfl
    obtain rfl | rfl | rfl : c = 3 ∨ c = 4 ∨ c = 5 := by omega
    all_goals
      norm_num at h ⊢
      field_simp at h
      rw [← Nat.cast_inj (R := ℚ)]
      push_cast
      linarith

end TauCeti
