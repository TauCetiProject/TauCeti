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

A vertex carries a clause label and a signed literal. Distinct vertices may carry the same
data, as when a list repeats a literal. A set is independent exactly when the labels are
distinct on it and a single truth assignment makes all its literals true.
-/

public section

open Std.Internal.Sat (Literal)

namespace TauCeti.Propositional

variable {α ι V : Type*} (tag : α → ι) (lit : α → Literal V)

/-- The conflict graph of occurrences labelled by clauses and signed literals. -/
def literalConflictGraph : SimpleGraph α :=
  SimpleGraph.fromRel fun p q ↦ tag p = tag q ∨ lit p = (lit q).negate

/-- Two vertices are adjacent exactly when they are distinct and either have the same
clause label or carry complementary literals. -/
@[simp, grind =]
theorem literalConflictGraph_adj {p q : α} :
    (literalConflictGraph tag lit).Adj p q ↔ p ≠ q ∧ (tag p = tag q ∨ lit p = (lit q).negate) := by
  rw [literalConflictGraph, SimpleGraph.fromRel_adj]
  refine and_congr_right fun _ ↦ ⟨?_, Or.inl⟩
  rintro (h | (h | h))
  · exact h
  · exact Or.inl h.symm
  · exact Or.inr (by simpa using (congrArg Literal.negate h).symm)

instance [DecidableEq α] [DecidableRel fun p q ↦ tag p = tag q ∨ lit p = (lit q).negate] :
    DecidableRel (literalConflictGraph tag lit).Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel
    fun p q ↦ tag p = tag q ∨ lit p = (lit q).negate).Adj)

variable {tag lit} {s : Set α}

/-- A set of occurrences with distinct clause labels is independent if all its literals
are true under the same assignment. -/
theorem isIndepSet_literalConflictGraph {τ : V → Bool} (htags : s.InjOn tag)
    (htrue : ∀ p ∈ s, τ (lit p).1 = (lit p).2) :
    (literalConflictGraph tag lit).IsIndepSet s := by
  intro p hp q hq hne hadj
  rcases ((literalConflictGraph_adj tag lit).mp hadj).2 with heq | hneg
  · exact hne (htags hp hq heq)
  · exact apply_negate_fst_eq_negate_snd_iff.mp (hneg ▸ htrue p hp) (htrue q hq)

/-- Each clause label occurs at most once in an independent set. -/
theorem injOn_tag_of_isIndepSet_literalConflictGraph
    (hs : (literalConflictGraph tag lit).IsIndepSet s) :
    s.InjOn tag := by
  intro p hp q hq htag
  by_contra hne
  exact hs hp hq hne ((literalConflictGraph_adj tag lit).mpr ⟨hne, Or.inl htag⟩)

/-- An independent set contains no occurrences of complementary literals. -/
theorem negate_notMem_image_of_isIndepSet_literalConflictGraph
    (hs : (literalConflictGraph tag lit).IsIndepSet s) :
    ∀ l ∈ lit '' s, l.negate ∉ lit '' s := by
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hneg⟩
  have hne : q ≠ p := by
    rintro rfl
    simpa using congrArg Prod.snd hneg
  exact hs hq hp hne ((literalConflictGraph_adj tag lit).mpr ⟨hne, Or.inr hneg⟩)

/-- One truth assignment makes every literal selected by an independent set true. -/
theorem exists_assignment_of_isIndepSet_literalConflictGraph
    (hs : (literalConflictGraph tag lit).IsIndepSet s) :
    ∃ τ : V → Bool, ∀ p ∈ s, τ (lit p).1 = (lit p).2 := by
  simpa only [Set.forall_mem_image] using
    exists_assignment_of_negate_notMem (negate_notMem_image_of_isIndepSet_literalConflictGraph hs)

end TauCeti.Propositional
