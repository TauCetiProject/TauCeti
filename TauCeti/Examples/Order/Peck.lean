/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Data.Finset.Grade
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.IntervalCases
import TauCeti.Order.Peck.Basic

/-!
# Examples of Peck orders

The Boolean lattice `Finset (Fin 1)`, the two-element chain `∅ < {0}` graded by cardinality, is
Peck of total rank `1`: each of its two levels has one element, and since the whole order is a
chain, a set containing no chain of `k + 1` elements has at most `k` elements.
-/

open Finset TauCeti

/-- Each level of `Finset (Fin 1)` up to the total rank has one element. -/
example : ∀ k ≤ 1, #{s : Finset (Fin 1) | grade ℕ s = k} = 1 := by
  decide

example : IsPeck (Finset (Fin 1)) 1 where
  grade_le s := by simpa using s.card_le_univ
  card_filter_grade_eq_sub {k} hk := by interval_cases k <;> decide
  monotoneOn_card_filter_grade_eq := by
    intro k hk l hl _
    simp_all
  card_le_sum_of_forall_isChain {k} hk s hs := by
    have hchain : IsChain (· ≤ ·) (s : Set (Finset (Fin 1))) := fun x _ y _ _ ↦ by
      rcases x.eq_empty_or_nonempty with rfl | hx
      · exact .inl (empty_subset y)
      · exact .inr (subset_univ y |>.trans_eq (eq_univ_of_card x
          (le_antisymm x.card_le_univ (by simpa using hx.card_pos))).symm)
    refine (hs s subset_rfl hchain).trans_eq ?_
    interval_cases k <;> decide
