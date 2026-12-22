/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Lex
import TauCeti.Data.List.Lex

/-!
# Insertion and the lexicographic order on lists

Inserting two lists of the same length after prefixes of the same length, the smaller one in the
smaller list, keeps the lexicographic order
(`List.append_append_le_append_append_of_length_eq`).
-/

public section

namespace List

/-- If `l₁ ++ l₂ ≤ l₁' ++ l₂'`, where `l₁` and `l₁'` have the same length, then inserting `m ≤ m'`
of the same length after `l₁` and `l₁'` keeps the lexicographic order. -/
theorem append_append_le_append_append_of_length_eq {α : Type*} [LinearOrder α]
    {l₁ l₁' m m' l₂ l₂' : List α} (hl : l₁.length = l₁'.length) (hm : m.length = m'.length)
    (hmm : m ≤ m') (h : l₁ ++ l₂ ≤ l₁' ++ l₂') : l₁ ++ (m ++ l₂) ≤ l₁' ++ (m' ++ l₂') := by
  rcases lt_trichotomy l₁ l₁' with h₁ | rfl | h₁
  · exact (Lex.append_of_length_eq h₁ hl _ _ : _ < _).le
  · have h₂ : l₂ ≤ l₂' := not_lt.1 fun h₂ ↦ h.not_gt (append_left_lt h₂)
    rcases hmm.lt_or_eq with hmm | rfl
    · exact (append_left_lt (Lex.append_of_length_eq hmm hm _ _ : _ < _)).le
    · rcases h₂.lt_or_eq with h₂ | rfl
      · exact (append_left_lt (append_left_lt h₂)).le
      · exact le_rfl
  · exact absurd h (not_le.2 (Lex.append_of_length_eq h₁ hl.symm _ _))

end List
