/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Cycle
public import TauCeti.Data.List.Zip

/-!
# Chains on extended lists

A list extended by one entry is a chain exactly when the list is a chain whose last entry is related
to the new one. In particular a list followed by its first entry is a chain exactly when the list is
a chain whose last entry is related to its first.

A list followed by itself is a chain for a relation exactly when the list is a chain as a cycle:
consecutive entries are related, and so is the last entry to the first. This cyclic condition is
invariant under rotating the list, and it can be assembled from two chains, one leading from a
nonempty block to another and one leading back.

The chain relation also holds on every member of the list of consecutive pairs.

A list of labels and multiplicities `(a, k)` spells the list in which every label `a` is repeated
`k` times. Merging neighbouring entries with the same label gives a list which is not longer, spells
the same list, and in which consecutive labels are different.
-/

public section

namespace List

variable {α : Type*} {R : α → α → Prop}

/-- The chain relation holds on every pair occurring consecutively in the list. -/
theorem IsChain.rel_of_mem_consecutivePairs {l : List α} {a b : α}
    (hl : l.IsChain R) (he : (a, b) ∈ l.consecutivePairs) : R a b := by
  induction l with
  | nil => simp [consecutivePairs] at he
  | cons c t ih =>
    cases t with
    | nil => simp [consecutivePairs] at he
    | cons d t =>
      rw [consecutivePairs_cons_cons, mem_cons] at he
      rcases he with he | he
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he.symm
        exact (isChain_cons_cons.mp hl).1
      · exact ih (isChain_cons_cons.mp hl).2 he

/-- A list extended by one entry is a chain exactly when the list is a chain whose last entry, if
any, is related to the new entry. -/
theorem isChain_append_singleton_iff {l : List α} {a : α} :
    (l ++ [a]).IsChain R ↔ l.IsChain R ∧ ∀ x ∈ l.getLast?, R x a := by
  simp [isChain_append]

/-- A list followed by its first entry is a chain exactly when the list is a chain whose last entry,
if the list is nonempty, is related to its first entry. -/
theorem isChain_append_take_one_iff {l : List α} :
    (l ++ l.take 1).IsChain R ↔ l.IsChain R ∧ ∀ h : l ≠ [], R (l.getLast h) (l.head h) := by
  cases l with
  | nil => simp
  | cons a l =>
    rw [take_one, head?_cons, Option.toList_some, isChain_append_singleton_iff,
      getLast?_eq_some_getLast (cons_ne_nil a l)]
    simp

/-- A list followed by itself is a chain exactly when the list is a chain as a cycle. -/
theorem isChain_append_self_iff {l : List α} :
    (l ++ l).IsChain R ↔ Cycle.Chain R (l : Cycle α) := by
  cases l with
  | nil => simp
  | cons a l =>
    rw [Cycle.chain_coe_cons]
    refine ⟨fun h => h.prefix ⟨l, by simp⟩, fun h => ?_⟩
    simpa using h.append_overlap (l₁ := a :: l) (l₂ := [a]) (l₃ := l)
      (by simpa using h.left_of_append) (by simp)

/-- The chain condition on a list followed by itself is invariant under rotating the list. -/
theorem IsRotated.isChain_append_self_iff {l l' : List α} (h : l ~r l') :
    (l ++ l).IsChain R ↔ (l' ++ l').IsChain R := by
  rw [List.isChain_append_self_iff, List.isChain_append_self_iff, Cycle.coe_eq_coe.2 h]

/-- A cyclic version of `List.IsChain.append_overlap`: chains running from a nonempty block `l₁`
to a nonempty block `l₃` and from `l₃` back to `l₁` close up to a chain on the cycle
`l₁ ++ l₂ ++ l₃ ++ l₄`. -/
theorem IsChain.append_self_of_overlap {l₁ l₂ l₃ l₄ : List α} (h : (l₁ ++ l₂ ++ l₃).IsChain R)
    (h' : (l₃ ++ l₄ ++ l₁).IsChain R) (h₁ : l₁ ≠ []) (h₃ : l₃ ≠ []) :
    (l₁ ++ l₂ ++ l₃ ++ l₄ ++ (l₁ ++ l₂ ++ l₃ ++ l₄)).IsChain R := by
  have g : (l₁ ++ l₂ ++ l₃ ++ l₄ ++ l₁).IsChain R := by
    simpa using h.append_overlap (by simpa using h') h₃
  simpa using g.append_overlap (l₃ := l₂ ++ l₃ ++ l₄) (g.prefix ⟨l₁, by simp⟩) h₁

/-- Every list of labels and multiplicities spells the same list of labels as one which is not
longer and in which consecutive labels are different: adjacent blocks with the same label merge. -/
theorem exists_isChain_ne_flatMap_replicate_eq (w : List (α × ℕ)) : ∃ w' : List (α × ℕ),
    w'.length ≤ w.length ∧ (w'.map Prod.fst).IsChain (· ≠ ·) ∧
      (w.flatMap fun x ↦ replicate x.2 x.1) = w'.flatMap fun x ↦ replicate x.2 x.1 := by
  induction w with
  | nil => exact ⟨[], le_rfl, by simp, rfl⟩
  | cons x w ih =>
    obtain ⟨w', hlen, hchain, heq⟩ := ih
    rcases w' with _ | ⟨y, v⟩
    · exact ⟨[x], by simp, by simp, by simp [heq]⟩
    by_cases hxy : x.1 = y.1
    · exact ⟨(y.1, x.2 + y.2) :: v, by simpa using hlen.trans (Nat.le_succ _),
        by simpa using hchain, by simp [heq, hxy, ← append_assoc]⟩
    · exact ⟨x :: y :: v, by simpa using hlen, by simpa [hxy] using hchain, by simp [heq]⟩

end List
