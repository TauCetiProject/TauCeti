/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer, The Tau Ceti contributors
-/
module

import TauCeti.SetTheory.Forcing.FinitePartialFunction
import TauCeti.SetTheory.Forcing.RegularCompletion.Filter

/-!
# Regression examples: Cohen conditions

Cohen conditions are finite partial functions from `ℕ` to `Bool`. The examples exercise
compatibility on singleton conditions.

* `{0 ↦ false}` and `{1 ↦ true}` agree, since they decide different coordinates, so they have a
  common strengthening.
* `{0 ↦ false}` and `{0 ↦ true}` conflict at `0`, so they have none.
* No filter of Cohen conditions, for instance the finite restrictions of a real, generates an
  ultrafilter of the regular-open completion: there are countably many conditions, and each has
  two incompatible strengthenings.

## References

* Adapted from the sanity examples of `cameronfreer/forcing` at commit `5d77761d`,
  `Forcing/Cohen/Basic.lean`.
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

-- No filter of Cohen conditions generates an ultrafilter of the regular-open completion.
example (G : Order.PFilter (FinitePartialFunction fun _ : ℕ => Bool)) :
    ¬(regularCompletionMap.generatedFilter G).IsPrime :=
  regularCompletionMap.not_isPrime_generatedFilter (forall_exists_incompatible_iff.2 <|
    Set.infinite_univ.mono fun _ _ ↦ inferInstanceAs (Nontrivial Bool)) G
