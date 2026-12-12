/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import TauCeti.Logic.Propositional.Clause

/-!
# Conflict graphs of signed literals with clause labels

An occurrence has a clause label and a signed literal. The graph distinguishes occurrences
even when both labels agree, so it also works for input formats containing repeated literals.
-/

public section

open Std.Sat (Literal)

namespace TauCeti.Propositional

variable {α ι V : Type*} (tag : α → ι) (lit : α → Literal V)

/-- Different occurrences conflict when they come from the same clause or have opposite
literals. -/
def literalConflictGraph : SimpleGraph α :=
  SimpleGraph.fromRel fun p q ↦ tag p = tag q ∨ lit p = (lit q).negate

/-- The defining conflict condition is symmetric. -/
@[simp] theorem literalConflictGraph_adj {p q : α} :
    (literalConflictGraph tag lit).Adj p q ↔ p ≠ q ∧ (tag p = tag q ∨ lit p = (lit q).negate) := by
  rw [literalConflictGraph, SimpleGraph.fromRel_adj]
  refine and_congr_right fun _ ↦ ⟨?_, Or.inl⟩
  rintro (h | (h | h))
  · exact h
  · exact Or.inl h.symm
  · exact Or.inr (by simpa using (congrArg Literal.negate h).symm)

instance [DecidableEq α] [DecidableEq ι] [DecidableEq V] :
    DecidableRel (literalConflictGraph tag lit).Adj :=
  fun _ _ ↦ decidable_of_iff' _ (literalConflictGraph_adj tag lit)

variable {tag lit}

/-- Choosing a true literal for each of several distinct clause labels gives an independent
set of occurrences. The choices need not cover every clause of a formula. -/
theorem literalConflictGraph_isIndepSet_range {β : Type*} {pick : β → α} {τ : V → Bool}
    (htags : Function.Injective (tag ∘ pick))
    (htrue : ∀ i, τ (lit (pick i)).1 = (lit (pick i)).2) :
    (literalConflictGraph tag lit).IsIndepSet (Set.range pick) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne hadj
  rcases ((literalConflictGraph_adj tag lit).mp hadj).2 with heq | hneg
  · exact hne (congrArg pick (htags heq))
  · simpa [hneg, htrue j] using htrue i

/-- Each clause label occurs at most once in an independent set. -/
theorem literalConflictGraph_injOn_tag {s : Set α}
    (hs : (literalConflictGraph tag lit).IsIndepSet s) :
    s.InjOn tag := by
  intro p hp q hq htag
  by_contra hne
  exact hs hp hq hne ((literalConflictGraph_adj tag lit).mpr ⟨hne, Or.inl htag⟩)

/-- A single truth assignment makes the literals at every vertex of an independent set true. -/
theorem literalConflictGraph_exists_assignment {s : Set α}
    (hs : (literalConflictGraph tag lit).IsIndepSet s) :
    ∃ τ : V → Bool, ∀ p ∈ s, τ (lit p).1 = (lit p).2 := by
  classical
  refine ⟨fun v ↦ decide (∃ p ∈ s, lit p = (v, true)), ?_⟩
  intro p hp
  generalize hl : lit p = l
  obtain ⟨v, b⟩ := l
  cases b
  · apply decide_eq_false
    rintro ⟨q, hq, hqv⟩
    have hne : p ≠ q := by
      rintro rfl
      exact Bool.false_ne_true (congrArg Prod.snd (hl.symm.trans hqv))
    exact hs hp hq hne ((literalConflictGraph_adj tag lit).mpr
      ⟨hne, Or.inr (hl.trans (congrArg Literal.negate hqv.symm))⟩)
  · exact decide_eq_true ⟨p, hp, hl⟩

end TauCeti.Propositional
