/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Defs.LinearOrder
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Lattice.Nat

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
* `TauCeti.Priority.TruePath.truePath`, `TauCeti.Priority.TruePath.node`: the true path, and its
  node of each length.
* `TauCeti.Priority.TruePath.LeftOf`, `TauCeti.Priority.TruePath.InitializedAt`.

## Main results

* `TauCeti.Priority.TruePath.IsLiminfOutcome.unique`: a node has at most one liminf outcome.
* `TauCeti.Priority.TruePath.isLiminfOutcome_truePath`,
  `TauCeti.Priority.TruePath.infinite_visits_node`: the true path follows the liminf outcomes and
  is visited infinitely often.
* `TauCeti.Priority.TruePath.finite_visits_of_leftOf_node`: nodes strictly left of the true path
  are visited finitely often.
* `TauCeti.Priority.TruePath.eq_node_or_leftOf_of_infinite_visits`: a node visited infinitely often
  lies on the true path or to its right.
* `TauCeti.Priority.TruePath.finite_initializedAt_node`: a node on the true path is initialized
  finitely often.

## References

* A. W. Miller, *Lecture notes in computability theory* (Math 773, University of Wisconsin), §32,
  pp. 68–71.
-/

public section

open Set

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
theorem mem_decisionStages : s ∈ decisionStages δ β ↔ β <+: δ s ∧ β ≠ δ s := Iff.rfl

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
  · simp [mem_decisionStages, h, Ne.symm h]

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
theorem mem_leftVisits : s ∈ leftVisits δ β o ↔ ∃ o' < o, β ++ [o'] <+: δ s := Iff.rfl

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

/-- The node of length `n` on the true path. -/
noncomputable def node (h : HasLiminfs δ) (n : ℕ) : List O := (nodeAux h n).val

/-- The **true path**: the liminf outcome of each of its nodes. -/
noncomputable def truePath (h : HasLiminfs δ) (n : ℕ) : O :=
  (liminfOutcome (h _ (nodeAux h n).property)).val

variable (h : HasLiminfs δ)

/-- The true path starts at the root. -/
@[simp] theorem node_zero : node h 0 = [] := (rfl)

/-- The next node on the true path adds the liminf outcome. -/
theorem node_succ (n : ℕ) : node h (n + 1) = node h n ++ [truePath h n] := (rfl)

/-- The `n`th node has length `n`. -/
@[simp] theorem length_node (n : ℕ) : (node h n).length = n := by
  induction n with
  | zero => simp
  | succ n ih => simp [node_succ, ih]

/-- **Each node on the true path is visited infinitely often.** -/
theorem infinite_visits_node (n : ℕ) : (visits δ (node h n)).Infinite := (nodeAux h n).property

/-- **The true path consists of liminf outcomes.** -/
theorem isLiminfOutcome_truePath (n : ℕ) : IsLiminfOutcome δ (node h n) (truePath h n) :=
  (liminfOutcome (h _ (nodeAux h n).property)).property

/-- The nodes of the true path form a chain. -/
theorem node_prefix_node {m n : ℕ} (hmn : m ≤ n) : node h m <+: node h n := by
  induction n, hmn using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ n _ ih => exact ih.trans (node_succ h n ▸ List.prefix_append _ _)

/-- **The true path is a single branch**: a node below one of its nodes is its node of that
length. -/
theorem eq_node_of_prefix {n : ℕ} (hβ : β <+: node h n) : β = node h β.length :=
  (List.prefix_of_prefix_length_le hβ
    (node_prefix_node h (by simpa using hβ.length_le)) (by simp)).eq_of_length (by simp)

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

/-- `β` is **initialized** at stage `s` when the guess `δ s` lies strictly left of `β`. -/
def InitializedAt (δ : ℕ → List O) (β : List O) (s : ℕ) : Prop := LeftOf (δ s) β

/-- Unfolding lemma for `TauCeti.Priority.TruePath.InitializedAt`. -/
theorem initializedAt_iff : InitializedAt δ β s ↔ LeftOf (δ s) β := Iff.rfl

/-- **A node on the true path is initialized only finitely often.** -/
theorem finite_initializedAt_node (n : ℕ) : {s | InitializedAt δ (node h n) s}.Finite := by
  refine ((finite_Iio n).biUnion fun k _ => (isLiminfOutcome_truePath h k).2).subset ?_
  rintro s ⟨η, o, o', hlt, h₁, h₂⟩
  -- the branching node `η` and the outcome `o` lie on the true path
  have hη : η = node h η.length := eq_node_of_prefix h ((List.prefix_append _ _).trans h₂)
  have ho : η ++ [o] = node h η.length ++ [truePath h η.length] := by
    simpa [node_succ] using eq_node_of_prefix h h₂
  obtain rfl : o = truePath h η.length := by simpa using (List.append_inj ho (by simp)).2
  exact mem_biUnion (by simpa [Nat.succ_le_iff] using h₂.length_le) ⟨o', hlt, hη ▸ h₁⟩

/-- **Nodes strictly left of the true path are visited only finitely often.** -/
theorem finite_visits_of_leftOf_node {n : ℕ} (hγ : LeftOf γ (node h n)) : (visits δ γ).Finite :=
  (finite_initializedAt_node h n).subset fun _ hs => hγ.mono hs (List.prefix_refl _)

end Order

section LinearOrder

variable [LinearOrder O]

/-- **The liminf outcome is unique.** -/
theorem IsLiminfOutcome.unique {o' : O} (h : IsLiminfOutcome δ β o)
    (h' : IsLiminfOutcome δ β o') : o = o' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact h.1 (h'.2.subset fun s hs => ⟨o, hlt, hs⟩)
  · exact h'.1 (h.2.subset fun s hs => ⟨o', hlt, hs⟩)

/-- Two nodes of the same length are equal or one lies left of the other. -/
theorem eq_or_leftOf_or_leftOf (h : β.length = γ.length) : β = γ ∨ LeftOf β γ ∨ LeftOf γ β := by
  induction β using List.reverseRecOn generalizing γ with
  | nil => exact .inl (List.eq_nil_of_length_eq_zero h.symm).symm
  | append_singleton β a ih =>
    obtain rfl | ⟨γ, b, rfl⟩ := γ.eq_nil_or_concat'
    · simp at h
    have hβ := List.prefix_append β [a]
    have hγ := List.prefix_append γ [b]
    rcases ih (by simpa using h) with rfl | hl | hl
    · rcases lt_trichotomy a b with hab | rfl | hab
      · exact .inr (.inl ⟨β, b, a, hab, List.prefix_refl _, List.prefix_refl _⟩)
      · exact .inl rfl
      · exact .inr (.inr ⟨β, a, b, hab, List.prefix_refl _, List.prefix_refl _⟩)
    · exact .inr (.inl (hl.mono hβ hγ))
    · exact .inr (.inr (hl.mono hγ hβ))

/-- **The true path is the leftmost path visited infinitely often**: a node visited infinitely often
lies on the true path or strictly to its right. -/
theorem eq_node_or_leftOf_of_infinite_visits (h : HasLiminfs δ) (hγ : (visits δ γ).Infinite) :
    γ = node h γ.length ∨ LeftOf (node h γ.length) γ :=
  (eq_or_leftOf_or_leftOf (by simp)).imp_right fun hl =>
    hl.resolve_left fun hl => hγ (finite_visits_of_leftOf_node h hl)

end LinearOrder

end TauCeti.Priority.TruePath
