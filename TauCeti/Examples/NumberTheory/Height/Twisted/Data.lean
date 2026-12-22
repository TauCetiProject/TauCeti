/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.Height.Twisted.Data

/-!
# Tests of the normalization of twisted-height data

Over `ℚ` in dimension two, with the coordinate forms at every place, the weights `(a, -a)` at the
infinite place and `0` at the finite places are normalized exactly when `|a| ≤ 1`: their local sum
is zero and their only nonzero local maximum is `|a|`. So `a = 1/2` and `a = -1` give normalized
data and `a = 2` does not. The tests also check the coordinate forms with zero weights, and the
failure of local independence for a repeated coordinate form.
-/

open TauCeti TauCeti.GlobalNumberFields

/-- The coordinate forms with zero weights in `ℚ²` are normalized data. -/
example : IsTwistedData (coordForms ℚ 2) 0 :=
  isTwistedData_coordForms_zero ℚ le_rfl

open Classical in
/-- The weights `(a, -a)` at the infinite place of `ℚ` and `0` at the finite places, with the
coordinate forms, are normalized exactly when `|a| ≤ 1`. -/
example (a : ℝ) :
    IsTwistedData (coordForms ℚ 2)
      (Pi.single (M := fun _ : Place ℚ ↦ Fin 2 → ℝ) (Sum.inr Rat.infinitePlace) ![a, -a]) ↔
      |a| ≤ 1 := by
  have hmax : (⨆ i : Fin 2, ![a, -a] i) = |a| :=
    le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> simp [le_abs_self, neg_le_abs]) <| by
      rcases abs_choice a with h | h <;> rw [h]
      · exact le_ciSup_of_le (Set.finite_range _).bddAbove 0 (by simp)
      · exact le_ciSup_of_le (Set.finite_range _).bddAbove 1 (by simp)
  have h0 := isTwistedData_coordForms_zero ℚ (le_refl 2)
  rw [isTwistedData_single_iff, hmax]
  simp [h0.linearIndependent, h0.finite_forms]

open Classical in
/-- The weights `(2, -2)` at the infinite place still sum to zero locally, but their maximum `2`
exceeds `1`, so they are not normalized. -/
example : ¬ IsTwistedData (coordForms ℚ 2)
    (Pi.single (M := fun _ : Place ℚ ↦ Fin 2 → ℝ) (Sum.inr Rat.infinitePlace) ![2, -2]) := by
  intro h
  have := h.le_one (Sum.inr Rat.infinitePlace) 0
  norm_num at this

/-- Repeating the first coordinate form breaks local independence, even with zero weights. -/
example : ¬ IsTwistedData (fun _ : Place ℚ ↦ ![Pi.single 0 1, Pi.single 0 1]) 0 := by
  intro h
  have := (h.linearIndependent (Sum.inr Rat.infinitePlace)).injective.ne
    (show (0 : Fin 2) ≠ 1 by decide)
  simp at this
