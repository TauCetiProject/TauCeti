/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

/-!
# Partitions of the extended nonnegative reals

A condition that implies an invariant is infinite splits the infinite case of the
zero, positive finite, and infinite trichotomy into two disjoint cases.
-/

public section

open scoped ENNReal

namespace ENNReal

/-- If `u` implies `w = ⊤`, exactly one of four cases holds, in order:
`w` is zero, `w` is positive and finite, `w` is infinite and `u` fails, or `u` holds. -/
theorem existsUnique_zero_posFinite_top_split (w : ℝ≥0∞) (u : Prop) (hu : u → w = ⊤) :
    ∃! i : Fin 4, ![w = 0, 0 < w ∧ w < ⊤, w = ⊤ ∧ ¬u, u] i := by
  by_cases h : u
  · refine ⟨3, h, ?_⟩
    intro i
    fin_cases i <;> simp [hu h, h]
  rcases eq_or_ne w 0 with hz | hz
  · refine ⟨0, hz, ?_⟩
    intro i
    fin_cases i <;> simp [hz, h]
  rcases eq_or_lt_of_le (le_top : w ≤ ⊤) with ht | ht
  · refine ⟨2, ⟨ht, h⟩, ?_⟩
    intro i
    fin_cases i <;> simp [ht, h]
  · refine ⟨1, ⟨pos_of_ne_zero hz, ht⟩, ?_⟩
    intro i
    fin_cases i <;> simp [hz, ht.ne, h]

end ENNReal
