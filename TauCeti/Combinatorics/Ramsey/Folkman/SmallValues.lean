/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Ramsey.Folkman

import Mathlib.Tactic.IntervalCases

/-!
# The Folkman number for two generators in two colours

`TauCeti.folkmanNumber_two_fin_two`: the Folkman number for `m = 2` in two colours is `9`. Every
colouring of `{1, …, 9}` with two colours has positive integers `y < x` with `x + y ≤ 9` such that
`x`, `y` and `x + y` have one colour, and the colouring of `{1, …, 8}` with colour classes
`{1, 2, 4, 8}` and `{3, 5, 6, 7}` has none. This is Schur's theorem for two colours with distinct
summands; when `x = y` is allowed, `TauCeti.forall_exists_add_eq_iff_of_card_eq_two` gives `5` in
place of `9`.

The upper bound checks all `2 ^ 9` colourings of `{1, …, 9}`, and the lower bound is the explicit
colouring of `{1, …, 8}`.
-/

public section

namespace TauCeti

/-- Every colouring of `{1, …, 9}` with two colours has positive integers `y < x` with `x + y ≤ 9`
such that `x`, `y` and `x + y` have one colour. -/
theorem isFolkmanBound_two_fin_two : IsFolkmanBound 2 (Fin 2) 9 := by
  -- Check the `2 ^ 9` lists of colours of `1, …, 9`; the entry `0` is not used.
  have key : ∀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ : Fin 2, ∃ x < 9, ∃ y < 5, 0 < y ∧ y < x ∧ x + y ≤ 9 ∧
      [0, c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉][y]? = [0, c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉][x]? ∧
      [0, c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉][x + y]? =
        [0, c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉][x]? := by
    decide +kernel
  refine isFolkmanBound_two_iff.2 fun χ ↦ ?_
  obtain ⟨x, -, y, -, hy, hyx, hxy, h₁, h₂⟩ :=
    key (χ 1) (χ 2) (χ 3) (χ 4) (χ 5) (χ 6) (χ 7) (χ 8) (χ 9)
  have hχ (t : ℕ) (h1 : 1 ≤ t) (h9 : t ≤ 9) :
      [0, χ 1, χ 2, χ 3, χ 4, χ 5, χ 6, χ 7, χ 8, χ 9][t]? = some (χ t) := by
    interval_cases t <;> rfl
  have hx := hχ x (by omega) (by omega)
  rw [hχ y hy (by omega), hx, Option.some_inj] at h₁
  rw [hχ (x + y) (by omega) hxy, hx, Option.some_inj] at h₂
  exact ⟨x, y, hy, hyx, hxy, h₁, h₂⟩

/-- `8` is not a Folkman bound for `m = 2` in two colours: the colouring with colour `1` on
`3, 5, 6, 7` and `0` elsewhere has no positive integers `y < x` with `x + y ≤ 8` such that `x`, `y`
and `x + y` have one colour. -/
theorem not_isFolkmanBound_two_fin_two : ¬ IsFolkmanBound 2 (Fin 2) 8 := fun h ↦ by
  let χ : ℕ → Fin 2 := fun t ↦ if t ∈ ({3, 5, 6, 7} : Finset ℕ) then 1 else 0
  -- `0 < y` comes last: placed directly after the bound on `y`, the `Decidable` instance for the
  -- bounded quantifier is not found.
  have key : ∀ x < 8, ∀ y < x, x + y ≤ 8 → 0 < y → ¬ (χ y = χ x ∧ χ (x + y) = χ x) := by
    decide +kernel
  obtain ⟨x, y, hy, hyx, hxy, hχ⟩ := isFolkmanBound_two_iff.1 h χ
  exact key x (by omega) y hyx hxy hy hχ

/-- Check: with two colours, the Folkman number for `m = 2` is `9`. -/
@[simp]
theorem folkmanNumber_two_fin_two : folkmanNumber 2 (Fin 2) = 9 :=
  le_antisymm isFolkmanBound_two_fin_two.folkmanNumber_le
    (not_lt.1 fun h ↦ not_isFolkmanBound_two_fin_two
      ((isFolkmanBound_iff_folkmanNumber_le 2 8).2 (Nat.lt_succ_iff.1 h)))

end TauCeti
