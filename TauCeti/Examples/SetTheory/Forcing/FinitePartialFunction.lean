/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.SetTheory.Forcing.FinitePartialFunction

/-!
# Regression examples: Cohen conditions

Cohen conditions are finite partial functions from `ℕ` to `Bool`.

* `{0 ↦ false}` and `{1 ↦ true}` have a common strengthening: they decide different coordinates.
* `{0 ↦ false}` and `{0 ↦ true}` have none: they disagree at `0`.

A reversed order, or a union law claimed without agreement, would get one of these wrong.
-/

open TauCeti.Forcing FinitePartialFunction

-- `{0 ↦ false}` and `{1 ↦ true}` have a common strengthening.
example :
    ∃ r : FinitePartialFunction (fun _ : ℕ => Bool),
      r ≤ (∅ : FinitePartialFunction _).insert 0 false ∧
        r ≤ (∅ : FinitePartialFunction _).insert 1 true := by
  refine exists_le_le_iff_agree.2 (agree_iff.2 fun i b b' hp hq => ?_)
  rcases eq_or_ne i 0 with rfl | hi
  · simp at hq
  · simp [lookup_insert_of_ne hi] at hp

-- `{0 ↦ false}` and `{0 ↦ true}` have no common strengthening.
example :
    ¬ ∃ r : FinitePartialFunction (fun _ : ℕ => Bool),
      r ≤ (∅ : FinitePartialFunction _).insert 0 false ∧
        r ≤ (∅ : FinitePartialFunction _).insert 0 true := by
  rw [exists_le_le_iff_agree, agree_iff]
  intro h
  exact Bool.false_ne_true (h (lookup_insert_self (i := 0)) lookup_insert_self)
