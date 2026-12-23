/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Descriptive.WellFoundedTree
import Mathlib.Data.List.Lex

/-!
# Trees of strategies and the true path

In an infinite-injury construction the strategies are the nodes of a tree: a node is a finite
sequence of outcomes, and the outcomes are ordered from left to right. At each stage `s` the
construction guesses a node `δ s`. This file proves the combinatorics of the guesses, for an
arbitrary `δ : ℕ → List O`, with no computability.

A stage **visits** `β` when its guess extends `β`. An outcome `o` is a **liminf outcome** of `β`
when `β ⌢ o` is visited infinitely often and the nodes `β ⌢ o'`, for all `o' < o` together, only
finitely often. When every node visited infinitely often has a liminf outcome
(`TauCeti.Priority.TruePath.HasLiminfs`), following the liminf outcomes from the root gives the
**true path**. Each of its nodes is visited infinitely often, and nodes strictly to its left only
finitely often: it is the leftmost path visited infinitely often.

A node is **initialized** at a stage whose guess lies strictly to its left, so a node on the true
path is initialized only finitely often. A node to the right of the true path may be initialized
infinitely often. Initialization is a property of the guesses alone. It differs from **injury**,
the entry of a number below a use that a node protects, which is not treated here, and from
`TauCeti.Priority.initializationStages`, the stages after an action of a requirement of higher
priority in a linear list of requirements.

## Main definitions

* `TauCeti.Priority.TruePath.visits`, `TauCeti.Priority.TruePath.leftVisits`: the stages whose
  guess extends `β`, or extends `β ⌢ o'` for some `o' < o`.
* `TauCeti.Priority.TruePath.decisionStages`, `TauCeti.Priority.TruePath.terminalVisits`: the
  visits that record an outcome of `β`, and those whose guess is `β` itself.
* `TauCeti.Priority.TruePath.IsLiminfOutcome`, `TauCeti.Priority.TruePath.HasLiminfs`.
* `TauCeti.Priority.TruePath.truePath`: the true path, as a sequence of outcomes. Its node of
  length `n` is `Descriptive.Tree.initialSegment (truePath h) n`.
* `TauCeti.Priority.TruePath.LeftOf`, `TauCeti.Priority.TruePath.InitializedAt`.

## Main results

* `TauCeti.Priority.TruePath.IsLiminfOutcome.unique`: a node has at most one liminf outcome.
* `TauCeti.Priority.TruePath.isLiminfOutcome_truePath`,
  `TauCeti.Priority.TruePath.infinite_visits_initialSegment`: the true path follows the liminf
  outcomes and is visited infinitely often.
* `TauCeti.Priority.TruePath.finite_visits_of_leftOf_initialSegment`: nodes strictly left of the
  true path are visited finitely often.
* `TauCeti.Priority.TruePath.eq_initialSegment_or_leftOf_of_infinite_visits`: a node visited
  infinitely often lies on the true path or to its right.
* `TauCeti.Priority.TruePath.leftOf_iff_lt_and_not_prefix`: the left-of relation is the
  lexicographic order on nodes that do not extend one another.
* `TauCeti.Priority.TruePath.LeftOf.irrefl`, `TauCeti.Priority.TruePath.LeftOf.trans`,
  `TauCeti.Priority.TruePath.prefix_or_prefix_or_leftOf_or_leftOf`: the left-of relation is a strict
  order, and two nodes that it does not compare are comparable under extension.
* `TauCeti.Priority.TruePath.finite_initializedAt_initialSegment`: a node on the true path is
  initialized finitely often.

## References

* A. W. Miller, *Lecture notes in computability theory* (Math 773, University of Wisconsin), §32,
  pp. 68–71.
-/

public section

open Descriptive.Tree Set

namespace TauCeti.Priority.TruePath

variable {O : Type*} {δ : ℕ → List O} {β γ : List O} {o : O} {s : ℕ}

/-! ### Visits -/

/-- The stages whose guess extends `β`. -/
def visits (δ : ℕ → List O) (β : List O) : Set ℕ := {s | β <+: δ s}

/-- Membership in `TauCeti.Priority.TruePath.visits`. -/
@[simp] theorem mem_visits : s ∈ visits δ β ↔ β <+: δ s := Iff.rfl

/-- Every stage visits the root. -/
@[simp] theorem visits_nil : visits δ [] = univ := by ext; simp

/-- A longer node has fewer visits. -/
theorem visits_subset_visits (h : β <+: γ) : visits δ γ ⊆ visits δ β := fun _ => h.trans

/-- The **decision stages** of `β`: the visits whose guess extends `β` properly, and so records an
outcome of `β`. -/
def decisionStages (δ : ℕ → List O) (β : List O) : Set ℕ := {s | β <+: δ s ∧ β ≠ δ s}

/-- Membership in `TauCeti.Priority.TruePath.decisionStages`. -/
@[simp] theorem mem_decisionStages : s ∈ decisionStages δ β ↔ β <+: δ s ∧ β ≠ δ s := Iff.rfl

/-- The decision stages of `β` are the visits to the nodes `β ⌢ o`. -/
theorem mem_decisionStages_iff_exists : s ∈ decisionStages δ β ↔ ∃ o, s ∈ visits δ (β ++ [o]) := by
  refine ⟨fun ⟨⟨t, ht⟩, hne⟩ => ?_, fun ⟨o, ho⟩ => ⟨(List.prefix_append _ _).trans ho, ?_⟩⟩
  · obtain _ | ⟨o, t⟩ := t
    · simp [← ht] at hne
    · exact ⟨o, t, by simp [← ht]⟩
  · rintro h
    exact absurd (mem_visits.1 ho).length_le (by simp [← h])

/-- The **terminal visits** of `β`: the stages whose guess is `β` itself, recording no outcome. -/
def terminalVisits (δ : ℕ → List O) (β : List O) : Set ℕ := {s | δ s = β}

/-- Membership in `TauCeti.Priority.TruePath.terminalVisits`. -/
@[simp] theorem mem_terminalVisits : s ∈ terminalVisits δ β ↔ δ s = β := Iff.rfl

/-- Every visit is a decision stage or a terminal visit. -/
theorem decisionStages_union_terminalVisits (δ : ℕ → List O) (β : List O) :
    decisionStages δ β ∪ terminalVisits δ β = visits δ β := by
  ext s
  by_cases h : δ s = β
  · simp [h]
  · simp [h, Ne.symm h]

/-- **A node with finitely many terminal visits and infinitely many visits has infinitely many
decision stages.** -/
theorem infinite_decisionStages (hV : (visits δ β).Infinite) (hT : (terminalVisits δ β).Finite) :
    (decisionStages δ β).Infinite := by
  rw [← decisionStages_union_terminalVisits] at hV
  exact fun hD => hV (hD.union hT)

/-- **When the guess at stage `s` has length `s`, a node has at most one terminal visit**: the stage
equal to its length. -/
theorem terminalVisits_subset_of_length (hlen : ∀ s, (δ s).length = s) (β : List O) :
    terminalVisits δ β ⊆ {β.length} := by
  rintro s rfl
  exact (hlen s).symm

/-! ### Liminf outcomes and the true path -/

section Order

variable [LT O]

/-- The stages whose guess extends `β ⌢ o'` for some outcome `o'` left of `o`. -/
def leftVisits (δ : ℕ → List O) (β : List O) (o : O) : Set ℕ := {s | ∃ o' < o, β ++ [o'] <+: δ s}

/-- Membership in `TauCeti.Priority.TruePath.leftVisits`. -/
@[simp] theorem mem_leftVisits : s ∈ leftVisits δ β o ↔ ∃ o' < o, β ++ [o'] <+: δ s := Iff.rfl

/-- `o` is a **liminf outcome** of `β`: `β ⌢ o` is visited infinitely often, and the nodes `β ⌢ o'`,
for all `o' < o` together, only finitely often. -/
def IsLiminfOutcome (δ : ℕ → List O) (β : List O) (o : O) : Prop :=
  (visits δ (β ++ [o])).Infinite ∧ (leftVisits δ β o).Finite

/-- Unfolding lemma for `TauCeti.Priority.TruePath.IsLiminfOutcome`. -/
theorem isLiminfOutcome_iff :
    IsLiminfOutcome δ β o ↔ (visits δ (β ++ [o])).Infinite ∧ (leftVisits δ β o).Finite :=
  Iff.rfl

/-- Every node visited infinitely often has a liminf outcome. -/
def HasLiminfs (δ : ℕ → List O) : Prop :=
  ∀ β, (visits δ β).Infinite → ∃ o, IsLiminfOutcome δ β o

/-- Unfolding lemma for `TauCeti.Priority.TruePath.HasLiminfs`. -/
theorem hasLiminfs_iff :
    HasLiminfs δ ↔ ∀ β, (visits δ β).Infinite → ∃ o, IsLiminfOutcome δ β o :=
  Iff.rfl

/-- The entry after `β` of the guess at the least stage that visits `β ⌢ o` for a liminf outcome `o`
of `β`. -/
private noncomputable def liminfOutcome (hβ : ∃ o, IsLiminfOutcome δ β o) :
    {o : O // IsLiminfOutcome δ β o} :=
  have hs : ∃ o, IsLiminfOutcome δ β o ∧
      β ++ [o] <+: δ (sInf {s | ∃ o, IsLiminfOutcome δ β o ∧ β ++ [o] <+: δ s}) :=
    Nat.sInf_mem (s := {s | ∃ o, IsLiminfOutcome δ β o ∧ β ++ [o] <+: δ s})
      (hβ.elim fun o ho => ho.1.nonempty.imp fun _ hs => ⟨o, ho, hs⟩)
  have hlen : β.length < (δ (sInf {s | ∃ o, IsLiminfOutcome δ β o ∧ β ++ [o] <+: δ s})).length :=
    hs.elim fun _ h => by simpa [Nat.succ_le_iff] using h.2.length_le
  ⟨(δ (sInf {s | ∃ o, IsLiminfOutcome δ β o ∧ β ++ [o] <+: δ s}))[β.length], by
    obtain ⟨o, ho, h⟩ := hs
    simpa [← h.getElem (i := β.length) (by simp)] using ho⟩

/-- The true path by recursion: its nodes, each with its infinitely many visits. -/
private noncomputable def nodeAux (h : HasLiminfs δ) : ℕ → {β : List O // (visits δ β).Infinite}
  | 0 => ⟨[], by simpa using infinite_univ⟩
  | n + 1 =>
    let o := liminfOutcome (h _ (nodeAux h n).property)
    ⟨(nodeAux h n).val ++ [o.val], o.property.1⟩

/-- The **true path**: the liminf outcome of each of its nodes. Its node of length `n` is
`Descriptive.Tree.initialSegment (truePath h) n`. -/
noncomputable def truePath (h : HasLiminfs δ) (n : ℕ) : O :=
  (liminfOutcome (h _ (nodeAux h n).property)).val

variable (h : HasLiminfs δ)

/-- The recursion computes the initial segments of the true path. -/
private theorem nodeAux_val (n : ℕ) : (nodeAux h n).val = initialSegment (truePath h) n := by
  induction n with
  | zero => simp [nodeAux]
  | succ n ih => rw [initialSegment_succ, ← ih]; rfl

/-- **Each node on the true path is visited infinitely often.** -/
theorem infinite_visits_initialSegment (n : ℕ) :
    (visits δ (initialSegment (truePath h) n)).Infinite :=
  nodeAux_val h n ▸ (nodeAux h n).property

/-- **The true path consists of liminf outcomes.** -/
theorem isLiminfOutcome_truePath (n : ℕ) :
    IsLiminfOutcome δ (initialSegment (truePath h) n) (truePath h n) :=
  nodeAux_val h n ▸ (liminfOutcome (h _ (nodeAux h n).property)).property

/-- **The true path is a single branch**: a node below one of its nodes is its node of that
length. -/
theorem eq_initialSegment_of_prefix {n : ℕ} (hβ : β <+: initialSegment (truePath h) n) :
    β = initialSegment (truePath h) β.length :=
  (List.prefix_of_prefix_length_le hβ
    (initialSegment_prefix_initialSegment _ (by simpa using hβ.length_le)) (by simp)).eq_of_length
    (by simp)

/-! ### Left of the true path -/

/-- `γ` lies **strictly left** of `β`: they branch at a common node `η`, where `γ` takes an outcome
left of the outcome that `β` takes. -/
def LeftOf (γ β : List O) : Prop :=
  ∃ η o o', o' < o ∧ η ++ [o'] <+: γ ∧ η ++ [o] <+: β

/-- Unfolding lemma for `TauCeti.Priority.TruePath.LeftOf`. -/
theorem leftOf_iff : LeftOf γ β ↔ ∃ η o o', o' < o ∧ η ++ [o'] <+: γ ∧ η ++ [o] <+: β :=
  Iff.rfl

/-- Extending both nodes preserves being to the left. -/
theorem LeftOf.mono {γ' β' : List O} (h : LeftOf γ β) (hγ : γ <+: γ') (hβ : β <+: β') :
    LeftOf γ' β' := by
  obtain ⟨η, o, o', hlt, h₁, h₂⟩ := h
  exact ⟨η, o, o', hlt, h₁.trans hγ, h₂.trans hβ⟩

/-- No node lies to the left of the root. -/
@[simp] theorem not_leftOf_nil : ¬ LeftOf γ [] := by
  rintro ⟨η, o, o', -, -, h⟩
  simp at h

/-- The root lies to the left of no node. -/
@[simp] theorem not_nil_leftOf : ¬ LeftOf [] β := by
  rintro ⟨η, o, o', -, h, -⟩
  simp at h

/-- The left-of relation is the lexicographic comparison at the first difference: it compares the
first outcomes, and passes to the tails when they agree. -/
@[simp] theorem cons_leftOf_cons_iff {a b : O} :
    LeftOf (a :: γ) (b :: β) ↔ a < b ∨ a = b ∧ LeftOf γ β := by
  constructor
  · rintro ⟨_ | ⟨c, η⟩, o, o', hlt, h₁, h₂⟩
    · simp only [List.nil_append, List.cons_prefix_cons] at h₁ h₂
      exact .inl (h₁.1 ▸ h₂.1 ▸ hlt)
    · simp only [List.cons_append, List.cons_prefix_cons] at h₁ h₂
      exact .inr ⟨h₁.1.symm.trans h₂.1, η, o, o', hlt, h₁.2, h₂.2⟩
  · rintro (hlt | ⟨rfl, η, o, o', hlt, h₁, h₂⟩)
    · exact ⟨[], b, a, hlt, by simp, by simp⟩
    · exact ⟨a :: η, o, o', hlt, by simpa using h₁, by simpa using h₂⟩

/-- `β` is **initialized** at stage `s` when the guess `δ s` lies strictly left of `β`. -/
def InitializedAt (δ : ℕ → List O) (β : List O) (s : ℕ) : Prop := LeftOf (δ s) β

/-- Unfolding lemma for `TauCeti.Priority.TruePath.InitializedAt`. -/
theorem initializedAt_iff : InitializedAt δ β s ↔ LeftOf (δ s) β := Iff.rfl

/-- **A node on the true path is initialized only finitely often.** -/
theorem finite_initializedAt_initialSegment (n : ℕ) :
    {s | InitializedAt δ (initialSegment (truePath h) n) s}.Finite := by
  refine ((finite_Iio n).biUnion fun k _ => (isLiminfOutcome_truePath h k).2).subset ?_
  rintro s ⟨η, o, o', hlt, h₁, h₂⟩
  -- the branching node `η` and the outcome `o` lie on the true path
  have hη : η = initialSegment (truePath h) η.length :=
    eq_initialSegment_of_prefix h ((List.prefix_append _ _).trans h₂)
  have ho : η ++ [o] = initialSegment (truePath h) η.length ++ [truePath h η.length] := by
    simpa [initialSegment_succ] using eq_initialSegment_of_prefix h h₂
  obtain rfl : o = truePath h η.length := by simpa using (List.append_inj ho (by simp)).2
  exact mem_biUnion (by simpa [Nat.succ_le_iff] using h₂.length_le) ⟨o', hlt, hη ▸ h₁⟩

/-- **Nodes strictly left of the true path are visited only finitely often.** -/
theorem finite_visits_of_leftOf_initialSegment {n : ℕ}
    (hγ : LeftOf γ (initialSegment (truePath h) n)) : (visits δ γ).Finite :=
  (finite_initializedAt_initialSegment h n).subset fun _ hs => hγ.mono hs (List.prefix_refl _)

end Order

/-! ### The left-of relation is a strict order -/

section Preorder

variable [Preorder O]

/-- **The left-of relation is the lexicographic order without extension**: `γ` lies to the left of
`β` when it is lexicographically smaller and `β` does not extend it. -/
theorem leftOf_iff_lt_and_not_prefix : LeftOf γ β ↔ γ < β ∧ ¬ γ <+: β := by
  induction γ generalizing β with
  | nil => simp
  | cons a γ ih =>
    obtain _ | ⟨b, β⟩ := β
    · simp
    rw [cons_leftOf_cons_iff, List.cons_lt_cons_iff, List.cons_prefix_cons, ih]
    have : a < b → a ≠ b := ne_of_lt
    tauto

/-- No node lies to the left of itself. -/
@[simp] theorem LeftOf.irrefl (β : List O) : ¬ LeftOf β β := fun h =>
  (leftOf_iff_lt_and_not_prefix.1 h).2 (List.prefix_refl _)

/-- A node does not extend a node to its left. -/
theorem LeftOf.not_left_prefix (h : LeftOf γ β) : ¬ γ <+: β :=
  (leftOf_iff_lt_and_not_prefix.1 h).2

/-- Two nodes do not each lie to the left of the other. -/
theorem LeftOf.asymm (h : LeftOf γ β) : ¬ LeftOf β γ := fun h' =>
  List.lt_asymm (leftOf_iff_lt_and_not_prefix.1 h).1 (leftOf_iff_lt_and_not_prefix.1 h').1

/-- Being to the left is transitive. -/
theorem LeftOf.trans {α : List O} (h : LeftOf α β) (h' : LeftOf β γ) : LeftOf α γ :=
  leftOf_iff_lt_and_not_prefix.2
    ⟨List.lt_trans (leftOf_iff_lt_and_not_prefix.1 h).1 (leftOf_iff_lt_and_not_prefix.1 h').1,
      -- if `γ` extended `α`, it would lie to the left of `β`
      fun hp => h'.asymm (h.mono hp (List.prefix_refl _))⟩

/-- A node does not extend a node to its right. -/
theorem LeftOf.not_right_prefix (h : LeftOf γ β) : ¬ β <+: γ := fun hp =>
  LeftOf.irrefl _ (h.mono (List.prefix_refl _) hp)

/-- **A stage that initializes a node does not visit it.** -/
theorem InitializedAt.notMem_visits (h : InitializedAt δ β s) : s ∉ visits δ β :=
  LeftOf.not_right_prefix h

end Preorder

section LinearOrder

variable [LinearOrder O]

/-- **The liminf outcome is unique.** -/
theorem IsLiminfOutcome.unique {o' : O} (h : IsLiminfOutcome δ β o)
    (h' : IsLiminfOutcome δ β o') : o = o' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact h.1 (h'.2.subset fun s hs => ⟨o, hlt, hs⟩)
  · exact h'.1 (h.2.subset fun s hs => ⟨o', hlt, hs⟩)

/-- **Any two nodes are comparable**: one extends the other, or one lies to the left of the
other. -/
theorem prefix_or_prefix_or_leftOf_or_leftOf (β γ : List O) :
    β <+: γ ∨ γ <+: β ∨ LeftOf β γ ∨ LeftOf γ β := by
  simp only [leftOf_iff_lt_and_not_prefix]
  rcases lt_trichotomy β γ with h | rfl | h
  · tauto
  · exact .inl (List.prefix_refl _)
  · tauto

/-- **The true path is the leftmost path visited infinitely often**: a node visited infinitely often
lies on the true path or strictly to its right. -/
theorem eq_initialSegment_or_leftOf_of_infinite_visits (h : HasLiminfs δ)
    (hγ : (visits δ γ).Infinite) :
    γ = initialSegment (truePath h) γ.length ∨
      LeftOf (initialSegment (truePath h) γ.length) γ := by
  rcases prefix_or_prefix_or_leftOf_or_leftOf γ (initialSegment (truePath h) γ.length) with
    hp | hp | hl | hl
  · exact .inl (hp.eq_of_length (by simp))
  · exact .inl (hp.eq_of_length (by simp)).symm
  · exact absurd (finite_visits_of_leftOf_initialSegment h hl) hγ
  · exact .inr hl

end LinearOrder

end TauCeti.Priority.TruePath
