/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.VanDerWaerden

import Mathlib.Tactic.IntervalCases

/-!
# Small van der Waerden numbers

`Combinatorics.vdWNumber_three_fin_two`: the van der Waerden number for three-term progressions in
two colours is `9`. The upper bound checks all colourings of `{1, …, 9}`, and the lower bound is an
explicit colouring of `{1, …, 8}`.
-/

public section

open Finset

namespace Combinatorics

/-- Every colouring of `{1, …, 9}` with two colours has a monochromatic three-term progression. -/
theorem isVdWBound_three_fin_two : IsVdWBound 3 (Fin 2) 9 := by
  -- Check the `2 ^ 9` lists of colours of `1, …, 9`; the entry `0` is not used.
  have key : ∀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ : Fin 2, ∃ a < 8, ∃ d < 5, 0 < a ∧ 0 < d ∧
      a + 2 * d ≤ 9 ∧
      [0, x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉][a]? =
        [0, x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉][a + d]? ∧
      [0, x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉][a]? =
        [0, x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉][a + 2 * d]? := by
    decide +kernel
  refine isVdWBound_iff.2 fun χ ↦ ?_
  obtain ⟨a, -, d, -, ha, hd, had, h₁, h₂⟩ :=
    key (χ 1) (χ 2) (χ 3) (χ 4) (χ 5) (χ 6) (χ 7) (χ 8) (χ 9)
  have hχ (t : ℕ) (h1 : 1 ≤ t) (h9 : t ≤ 9) :
      [0, χ 1, χ 2, χ 3, χ 4, χ 5, χ 6, χ 7, χ 8, χ 9][t]? = some (χ t) := by
    interval_cases t <;> rfl
  rw [hχ a ha (by omega), hχ _ (by omega) (by omega), Option.some_inj] at h₁ h₂
  have h (j : ℕ) (hj : j < 3) : χ (a + j * d) = χ a := by
    interval_cases j
    · simp
    · simpa using h₁.symm
    · exact h₂.symm
  refine ⟨a, d, hd, fun j hj ↦ mem_Icc.2 ⟨by omega, ?_⟩, fun j hj j' hj' ↦
    (h j hj).trans (h j' hj').symm⟩
  have := Nat.mul_le_mul_right d (Nat.lt_succ_iff.1 hj)
  omega

/-- `8` is not a van der Waerden bound for three-term progressions in two colours, as the colouring
`1, 2, 5, 6 ↦ 0`, `3, 4, 7, 8 ↦ 1` shows. -/
theorem not_isVdWBound_three_fin_two : ¬ IsVdWBound 3 (Fin 2) 8 := fun h ↦ by
  obtain ⟨a, d, hd, hmem, hχ⟩ :=
    isVdWBound_iff.1 h fun n ↦ if n ∈ ({3, 4, 7, 8} : Finset ℕ) then 1 else 0
  have h0 := mem_Icc.1 (hmem 0 (by omega))
  have h2 := mem_Icc.1 (hmem 2 (by omega))
  have h01 := hχ 0 (by omega) 1 (by omega)
  have h02 := hχ 0 (by omega) 2 (by omega)
  have key : ∀ a ∈ Icc 1 6, ∀ d ∈ Icc 1 3, a + 2 * d ≤ 8 →
      ¬ ((a + 0 * d ∈ ({3, 4, 7, 8} : Finset ℕ) ↔ a + 1 * d ∈ ({3, 4, 7, 8} : Finset ℕ)) ∧
        (a + 0 * d ∈ ({3, 4, 7, 8} : Finset ℕ) ↔ a + 2 * d ∈ ({3, 4, 7, 8} : Finset ℕ))) := by
    decide
  have hiff {p q : Prop} [Decidable p] [Decidable q]
      (hpq : (if p then 1 else 0 : Fin 2) = if q then 1 else 0) : p ↔ q := by
    by_cases hp : p <;> by_cases hq : q <;> simp_all
  exact key a (mem_Icc.2 (by omega)) d (mem_Icc.2 (by omega)) h2.2 ⟨hiff h01, hiff h02⟩

/-- With two colours the van der Waerden number for three-term progressions is `9`. -/
@[simp]
theorem vdWNumber_three_fin_two : vdWNumber 3 (Fin 2) = 9 :=
  le_antisymm isVdWBound_three_fin_two.vdWNumber_le
    (not_lt.1 fun h ↦ not_isVdWBound_three_fin_two
      (isVdWBound_iff_vdWNumber_le.2 (Nat.lt_succ_iff.1 h)))

end Combinatorics
