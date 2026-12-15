/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.SetTheory.Forcing.FinitePartialFunction.Sequence.Basic

/-!
# Regression examples: finite binary sequences as Cohen conditions

The Cohen condition `{2 ↦ true}` is not the condition of any finite binary sequence, since its
domain `{2}` is not an initial segment of `ℕ`. It is strengthened by the condition of the sequence
`[false, false, true]` of length three, which fills the gaps at `0` and `1`. The conditions of the
incomparable sequences `[true]` and `[false]` have no common strengthening.
-/

open TauCeti.Forcing FinitePartialFunction

-- `{2 ↦ true}` is not the condition of a finite sequence: its domain is not an initial segment.
example (l : List Bool) :
    ofList l ≠ (∅ : FinitePartialFunction (fun _ : ℕ => Bool)).insert 2 true := by
  intro h
  have hk := congrArg keys h
  rw [keys_ofList, keys_insert, keys_empty] at hk
  have h2 : 2 < l.length := Finset.mem_range.1 (hk ▸ Finset.mem_insert_self 2 ∅)
  have h0 : 0 ∈ Finset.range l.length := Finset.mem_range.2 (by omega)
  rw [hk] at h0
  simp at h0

-- The condition of `[false, false, true]` strengthens `{2 ↦ true}`.
example :
    ofList [false, false, true] ≤
      (∅ : FinitePartialFunction (fun _ : ℕ => Bool)).insert 2 true := by
  rw [le_def]
  intro i b hb
  rcases eq_or_ne i 2 with rfl | hi
  · rw [lookup_insert_self] at hb
    simp [← Option.some_inj.1 hb]
  · simp [lookup_insert_of_ne hi] at hb

-- The conditions of incomparable sequences are incompatible.
example : ¬ ∃ r, r ≤ ofList [true] ∧ r ≤ ofList [false] := by
  simp [exists_le_ofList_le_ofList_iff]
