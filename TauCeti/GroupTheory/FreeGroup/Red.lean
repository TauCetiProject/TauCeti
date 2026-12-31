/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Reductions of signed words

Mathlib's `FreeGroup.Red` is the relation "`L` reduces to `L'` by deleting adjacent pairs of
inverse letters" between signed words. This file adds a description of the words that reduce to a
word with a given first letter, which complements `FreeGroup.Red.to_append_iff`: some occurrence of
the letter survives the reduction, and everything before it cancels
(`FreeGroup.Red.to_cons_iff`). In particular, a nonempty word `x L` reduces to the empty word if and
only if `L = L₁ x⁻¹ L₂` for words `L₁` and `L₂` that reduce to the empty word
(`FreeGroup.Red.cons_nil_iff`). The words that reduce to the empty word are those that represent `1`
in the free group (`FreeGroup.mk_eq_one_iff`).
-/

public section

namespace FreeGroup.Red

variable {α : Type*} {L L' : List (α × Bool)}

/-- A word reduces to a word with first letter `x` if and only if it has an occurrence of `x` such
that the word before it reduces to the empty word and the word after it to the remaining letters. -/
@[to_additive /-- A word reduces to a word with first letter `x` if and only if it has an occurrence
of `x` such that the word before it reduces to the empty word and the word after it to the remaining
letters. -/]
theorem to_cons_iff {x : α × Bool} :
    Red L (x :: L') ↔ ∃ L₁ L₂, L = L₁ ++ x :: L₂ ∧ Red L₁ [] ∧ Red L₂ L' := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨[], L', rfl, .refl, .refl⟩
    | head hs _ ih =>
      obtain ⟨L₁, L₂, h, h₁, h₂⟩ := ih
      obtain @⟨A, B, a, b⟩ := hs
      -- The deleted pair lies before the occurrence of `x` or after it.
      obtain ⟨C, rfl, rfl⟩ | ⟨C, rfl, hC⟩ := List.append_eq_append_iff.1 h
      · exact ⟨A ++ (a, b) :: (a, !b) :: C, L₂, by simp, .head .not h₁, h₂⟩
      · obtain ⟨rfl, rfl⟩ | ⟨C, rfl, rfl⟩ := List.cons_eq_append_iff.1 hC
        · exact ⟨L₁ ++ [(a, b), (a, !b)], L₂, by simp, .head .not (by rwa [List.append_nil]), h₂⟩
        · exact ⟨L₁, C ++ (a, b) :: (a, !b) :: B, by simp, h₁, .head .not h₂⟩
  · rintro ⟨L₁, L₂, rfl, h₁, h₂⟩
    exact append_append h₁ (cons_cons h₂)

/-- A nonempty word with first letter `x` reduces to the empty word if and only if `x` is followed
by a word `L₁ x⁻¹ L₂` such that `L₁` and `L₂` reduce to the empty word. -/
@[to_additive /-- A nonempty word with first letter `x` reduces to the empty word if and only if `x`
is followed by a word `L₁ (-x) L₂` such that `L₁` and `L₂` reduce to the empty word. -/]
theorem cons_nil_iff {x : α × Bool} :
    Red (x :: L) [] ↔ ∃ L₁ L₂, L = L₁ ++ (x.1, !x.2) :: L₂ ∧ Red L₁ [] ∧ Red L₂ [] :=
  cons_nil_iff_singleton.trans to_cons_iff

end FreeGroup.Red

/-- A signed word represents `1` in the free group if and only if it reduces to the empty word. -/
@[to_additive /-- A signed word represents `0` in the free additive group if and only if it reduces
to the empty word. -/]
theorem FreeGroup.mk_eq_one_iff {α : Type*} {L : List (α × Bool)} : mk L = 1 ↔ Red L [] := by
  simp [one_eq_mk, Red.exact, Relation.Join, Red.nil_iff]
