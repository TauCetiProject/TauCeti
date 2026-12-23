/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Stream.Init
public import Mathlib.Order.Filter.EventuallyConst
import Mathlib.Order.Filter.AtTopBot.ModEq
import Mathlib.Order.Filter.Cofinite
public import Mathlib.Order.WithBot

/-!
# Trees of strategies and the true path

An infinite-injury priority construction on a tree of strategies is abstracted here by its
*stage guesses* `δ : ℕ → List O`. The nodes of the tree are lists over a linearly ordered type `O`
of outcomes, a smaller outcome lying further *left*; `β ++ [o]` is the node below `β` along the
outcome `o`, and `β <+: γ` says that `γ` passes through `β`. At stage `s` the construction visits
the nodes on its current guess `δ s`.

The **liminf outcome** of a node `β` is an outcome `o` such that `β ++ [o]` is visited infinitely
often while the stages passing through `β ++ [o']` for some `o' < o` are finitely many
(`TauCeti.TruePath.IsLiminfOutcome`). Both conjuncts are needed: in the order `∞ < ⋯ < 1 < 0` the
least outcome taken infinitely often need not be one
(`TauCeti.TruePath.not_hasLiminfs_alternating`), and if every outcome is taken only finitely often
there is none (`TauCeti.TruePath.not_hasLiminfs_increasing`). Under the hypothesis
`TauCeti.TruePath.HasLiminfs δ` that every node visited infinitely often has a liminf outcome, the
liminf outcome is unique, and following it from the root defines the **true path**
`TauCeti.TruePath.truePath`, with nodes `TauCeti.TruePath.node`. Then:

* every node of the true path is visited infinitely often;
* a node strictly left of the true path is visited only finitely often, and every node visited
  infinitely often lies on the true path or strictly right of it, so the true path is the leftmost
  path visited infinitely often;
* a node of the true path is *initialized* (the guess lies strictly left of it) only finitely often,
  so a restraint that changes only at initialization stages stabilizes there, and the nodes left of
  it act only finitely often;
* a node is never injured by nodes to its right when each node enumerates above its own restraint
  and restraints bound the uses of the nodes to their left.

Nodes to the right of the true path may nevertheless be initialized infinitely often
(`TauCeti.TruePath.infinite_initializedAt_right`).

The **decision stages** of `β` are the visits whose guess extends `β` properly, and so record a
unique outcome of `β`; its **terminal visits** are the stages whose guess is `β` itself. When the
guess at stage `s` has length `s`, a node has at most one terminal visit, so a node visited
infinitely often has infinitely many decision stages.

The three notions *initialization*, *restraint change* and *injury* are kept apart: a restraint may
change, for instance by being released, without any injury.

These are the combinatorial facts on which the verification of a construction on a tree of
strategies rests, such as the Lachlan–Yates minimal pair on Miller's outcome tree.

## References

* A. W. Miller, *Lecture notes in computability theory*, University of Wisconsin, §32
  (pp. 68–73).
-/

public section

namespace TauCeti.TruePath

variable {O : Type*}

/-! ### Visits and liminf outcomes -/

section Visits

variable (δ : ℕ → List O)

/-- The **visits** of `β`: the stages whose guess passes through `β`. -/
def Visits (β : List O) : Set ℕ := {s | β <+: δ s}

/-- The stages whose guess passes through `β ++ [o']` for an outcome `o'` strictly left of `o`. -/
def LeftVisits [LT O] (β : List O) (o : O) : Set ℕ := {s | ∃ o' < o, β ++ [o'] <+: δ s}

/-- The **decision stages** of `β`: the visits whose guess extends `β` properly, and so record an
outcome of `β`. -/
def DecisionStages (β : List O) : Set ℕ := {s | β <+: δ s ∧ β.length < (δ s).length}

/-- The **terminal visits** of `β`: the stages whose guess is `β` itself, recording no outcome. -/
def TerminalVisits (β : List O) : Set ℕ := {s | δ s = β}

/-- `o` is the **liminf outcome** of `β`: the node `β ++ [o]` is visited infinitely often, and only
finitely many stages pass through `β ++ [o']` for an outcome `o'` strictly left of `o`. -/
def IsLiminfOutcome [LT O] (β : List O) (o : O) : Prop :=
  (Visits δ (β ++ [o])).Infinite ∧ (LeftVisits δ β o).Finite

/-- Every node visited infinitely often has a liminf outcome. This is the hypothesis under which
the true path exists. -/
def HasLiminfs [LT O] : Prop :=
  ∀ β, (Visits δ β).Infinite → ∃ o, IsLiminfOutcome δ β o

variable {δ}

theorem isLiminfOutcome_iff [LT O] {β : List O} {o : O} :
    IsLiminfOutcome δ β o ↔ (Visits δ (β ++ [o])).Infinite ∧ (LeftVisits δ β o).Finite :=
  Iff.rfl

theorem hasLiminfs_iff [LT O] :
    HasLiminfs δ ↔ ∀ β, (Visits δ β).Infinite → ∃ o, IsLiminfOutcome δ β o :=
  Iff.rfl

@[simp] theorem mem_visits {β : List O} {s : ℕ} : s ∈ Visits δ β ↔ β <+: δ s := Iff.rfl

@[simp] theorem mem_leftVisits [LT O] {β : List O} {o : O} {s : ℕ} :
    s ∈ LeftVisits δ β o ↔ ∃ o' < o, β ++ [o'] <+: δ s := Iff.rfl

@[simp] theorem mem_decisionStages {β : List O} {s : ℕ} :
    s ∈ DecisionStages δ β ↔ β <+: δ s ∧ β.length < (δ s).length := Iff.rfl

@[simp] theorem mem_terminalVisits {β : List O} {s : ℕ} : s ∈ TerminalVisits δ β ↔ δ s = β :=
  Iff.rfl

/-- Every stage visits the root. -/
@[simp] theorem visits_nil : Visits δ [] = Set.univ := by ext; simp

/-- A node is visited whenever a node below it is. -/
theorem visits_subset_of_prefix {β γ : List O} (h : β <+: γ) : Visits δ γ ⊆ Visits δ β :=
  fun _ hs => h.trans hs

/-- A visit of `β` either records an outcome of `β` or ends at `β`. -/
theorem visits_eq_union (β : List O) :
    Visits δ β = DecisionStages δ β ∪ TerminalVisits δ β := by
  ext s
  simp only [mem_visits, Set.mem_union, mem_decisionStages, mem_terminalVisits]
  refine ⟨fun hs => ?_, ?_⟩
  · by_cases hl : β.length < (δ s).length
    · exact Or.inl ⟨hs, hl⟩
    · exact Or.inr (hs.eq_of_length (le_antisymm hs.length_le (not_lt.1 hl))).symm
  · rintro (⟨hs, -⟩ | hs)
    · exact hs
    · exact hs ▸ List.prefix_refl _

/-- A stage passing through `β ++ [o]` is a decision stage of `β`. -/
theorem mem_decisionStages_of_prefix {β : List O} {o : O} {s : ℕ} (h : β ++ [o] <+: δ s) :
    s ∈ DecisionStages δ β :=
  ⟨(List.prefix_append _ _).trans h, by have := h.length_le; simp at this; omega⟩

/-- The decision stages of `β` are the stages passing through `β ++ [o]` for some outcome `o`, the
outcome of `β` they record. -/
theorem mem_decisionStages_iff_exists {β : List O} {s : ℕ} :
    s ∈ DecisionStages δ β ↔ ∃ o, β ++ [o] <+: δ s :=
  ⟨fun ⟨hp, hl⟩ => ⟨_, List.concat_get_prefix hp hl⟩,
    fun ⟨_, h⟩ => mem_decisionStages_of_prefix h⟩

/-- Two extensions of `β` by one outcome that are both prefixes of `l` agree, so the outcome a
decision stage of `β` records is unique. -/
theorem eq_of_append_singleton_prefix {β l : List O} {a b : O} (ha : β ++ [a] <+: l)
    (hb : β ++ [b] <+: l) : a = b := by
  simpa using (List.prefix_of_prefix_length_le ha hb (by simp)).eq_of_length (by simp)

/-- A node with infinitely many visits and finitely many terminal visits has infinitely many
decision stages. -/
theorem infinite_decisionStages {β : List O} (hV : (Visits δ β).Infinite)
    (hT : (TerminalVisits δ β).Finite) : (DecisionStages δ β).Infinite := by
  rw [visits_eq_union] at hV
  exact fun hD => hV (hD.union hT)

/-- When the guess at stage `s` has length `s`, the only possible terminal visit of `β` is the
stage `β.length`. -/
theorem terminalVisits_subset_singleton (hlen : ∀ s, (δ s).length = s) (β : List O) :
    TerminalVisits δ β ⊆ {β.length} := by
  intro s hs
  rw [mem_terminalVisits] at hs
  simp [← hs, hlen]

/-- When the guess at stage `s` has length `s`, a node has at most one terminal visit. -/
theorem subsingleton_terminalVisits (hlen : ∀ s, (δ s).length = s) (β : List O) :
    (TerminalVisits δ β).Subsingleton :=
  Set.subsingleton_singleton.anti (terminalVisits_subset_singleton hlen β)

/-- When the guess at stage `s` has length `s`, a node visited infinitely often has infinitely many
decision stages. -/
theorem infinite_decisionStages_of_length_eq (hlen : ∀ s, (δ s).length = s) {β : List O}
    (hV : (Visits δ β).Infinite) : (DecisionStages δ β).Infinite :=
  infinite_decisionStages hV (subsingleton_terminalVisits hlen β).finite

/-- **The liminf outcome is unique.** -/
theorem IsLiminfOutcome.unique [LinearOrder O] {β : List O} {o o' : O}
    (h : IsLiminfOutcome δ β o) (h' : IsLiminfOutcome δ β o') : o = o' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact h.1 (h'.2.subset fun s hs => ⟨o, hlt, hs⟩)
  · exact h'.1 (h.2.subset fun s hs => ⟨o', hlt, hs⟩)

end Visits

/-! ### Left of a node -/

section LeftOf

variable [LT O]

/-- `γ` lies **strictly left of** `β`: they branch at a common node `η`, `γ` through an outcome
strictly left of the one `β` passes through. -/
def LeftOf (γ β : List O) : Prop :=
  ∃ η o o', o' < o ∧ η ++ [o'] <+: γ ∧ η ++ [o] <+: β

theorem leftOf_iff {γ β : List O} :
    LeftOf γ β ↔ ∃ η o o', o' < o ∧ η ++ [o'] <+: γ ∧ η ++ [o] <+: β :=
  Iff.rfl

/-- A node below a node left of `β` is left of `β`. -/
theorem LeftOf.mono_left {γ γ' β : List O} (h : LeftOf γ β) (hγ : γ <+: γ') : LeftOf γ' β := by
  obtain ⟨η, o, o', hlt, h₁, h₂⟩ := h
  exact ⟨η, o, o', hlt, h₁.trans hγ, h₂⟩

/-- A node left of `β` is left of every node below `β`. -/
theorem LeftOf.mono_right {γ β β' : List O} (h : LeftOf γ β) (hβ : β <+: β') : LeftOf γ β' := by
  obtain ⟨η, o, o', hlt, h₁, h₂⟩ := h
  exact ⟨η, o, o', hlt, h₁, h₂.trans hβ⟩

/-- The root lies strictly left of no node. -/
@[simp] theorem not_leftOf_nil_left {β : List O} : ¬LeftOf [] β := by
  rintro ⟨η, o, o', -, h, -⟩
  simpa using h.length_le

/-- No node lies strictly left of the root. -/
@[simp] theorem not_leftOf_nil_right {γ : List O} : ¬LeftOf γ [] := by
  rintro ⟨η, o, o', -, -, h⟩
  simpa using h.length_le

/-- Being left of is preserved by a common first outcome. -/
theorem LeftOf.cons {γ β : List O} (h : LeftOf γ β) (a : O) : LeftOf (a :: γ) (a :: β) := by
  obtain ⟨η, o, o', hlt, h₁, h₂⟩ := h
  exact ⟨a :: η, o, o', hlt, by simpa using h₁, by simpa using h₂⟩

/-- `a :: γ` lies strictly left of `b :: β` when `a < b`, or when `a = b` and `γ` lies strictly
left of `β`. -/
@[simp] theorem leftOf_cons_cons_iff {a b : O} {γ β : List O} :
    LeftOf (a :: γ) (b :: β) ↔ a < b ∨ a = b ∧ LeftOf γ β := by
  refine ⟨?_, ?_⟩
  · rintro ⟨_ | ⟨c, η⟩, o, o', hlt, h₁, h₂⟩
    · simp only [List.nil_append, List.cons_prefix_cons, List.nil_prefix, and_true] at h₁ h₂
      exact Or.inl (h₁ ▸ h₂ ▸ hlt)
    · simp only [List.cons_append, List.cons_prefix_cons] at h₁ h₂
      exact Or.inr ⟨h₁.1.symm.trans h₂.1, η, o, o', hlt, h₁.2, h₂.2⟩
  · rintro (hab | ⟨rfl, h⟩)
    · exact ⟨[], b, a, hab, by simp, by simp⟩
    · exact h.cons a

end LeftOf

section LeftOfPreorder

variable [Preorder O]

/-- A node strictly left of `β` is not a prefix of `β`. -/
theorem LeftOf.not_prefix {γ β : List O} (h : LeftOf γ β) : ¬γ <+: β := by
  obtain ⟨η, o, o', hlt, h₁, h₂⟩ := h
  exact fun hp => hlt.ne (eq_of_append_singleton_prefix (h₁.trans hp) h₂)

/-- A node strictly left of `β` does not pass through `β`. -/
theorem LeftOf.not_prefix_left {γ β : List O} (h : LeftOf γ β) : ¬β <+: γ := by
  obtain ⟨η, o, o', hlt, h₁, h₂⟩ := h
  exact fun hp => hlt.ne (eq_of_append_singleton_prefix h₁ (h₂.trans hp))

/-- No node lies strictly left of itself. -/
theorem LeftOf.irrefl (γ : List O) : ¬LeftOf γ γ := fun h => h.not_prefix List.prefix_rfl

/-- Being strictly left of is transitive. -/
theorem LeftOf.trans : ∀ {γ β α : List O}, LeftOf γ β → LeftOf β α → LeftOf γ α
  | [], _, _, h, _ => (not_leftOf_nil_left h).elim
  | _, [], _, h, _ => (not_leftOf_nil_right h).elim
  | _, _ :: _, [], _, h' => (not_leftOf_nil_right h').elim
  | a :: γ, b :: β, c :: α, h, h' => by
    rw [leftOf_cons_cons_iff] at h h' ⊢
    rcases h with hab | ⟨rfl, h⟩ <;> rcases h' with hbc | ⟨rfl, h'⟩
    · exact Or.inl (hab.trans hbc)
    · exact Or.inl hab
    · exact Or.inl hbc
    · exact Or.inr ⟨rfl, h.trans h'⟩

/-- Being strictly left of is asymmetric. -/
theorem LeftOf.asymm {γ β : List O} (h : LeftOf γ β) : ¬LeftOf β γ :=
  fun h' => LeftOf.irrefl γ (h.trans h')

end LeftOfPreorder

/-- Any two nodes are comparable: one passes through the other, or one lies strictly left of the
other. -/
theorem prefix_or_prefix_or_leftOf_or_leftOf [LinearOrder O] :
    ∀ γ β : List O, γ <+: β ∨ β <+: γ ∨ LeftOf γ β ∨ LeftOf β γ
  | [], _ => Or.inl List.nil_prefix
  | _ :: _, [] => Or.inr (Or.inl List.nil_prefix)
  | a :: γ, b :: β => by
    rcases lt_trichotomy a b with hab | rfl | hab
    · exact Or.inr (Or.inr (Or.inl ⟨[], b, a, hab, by simp, by simp⟩))
    · rcases prefix_or_prefix_or_leftOf_or_leftOf γ β with h | h | h | h
      · exact Or.inl ((List.prefix_cons_inj a).2 h)
      · exact Or.inr (Or.inl ((List.prefix_cons_inj a).2 h))
      · exact Or.inr (Or.inr (Or.inl (h.cons a)))
      · exact Or.inr (Or.inr (Or.inr (h.cons a)))
    · exact Or.inr (Or.inr (Or.inr ⟨[], a, b, hab, by simp, by simp⟩))

/-- Two distinct nodes of the same length are comparable left to right. -/
theorem eq_or_leftOf_or_leftOf_of_length_eq [LinearOrder O] {γ β : List O}
    (hl : γ.length = β.length) : γ = β ∨ LeftOf γ β ∨ LeftOf β γ := by
  rcases prefix_or_prefix_or_leftOf_or_leftOf γ β with h | h | h | h
  · exact Or.inl (h.eq_of_length hl)
  · exact Or.inl (h.eq_of_length hl.symm).symm
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-! ### The true path -/

section TruePath

variable [LT O] {δ : ℕ → List O}

/-- The nodes of the true path, built by recursion along the chosen liminf outcomes and carrying
their infinitely many visits. -/
private noncomputable def truePathNode (h : HasLiminfs δ) :
    ℕ → {β : List O // (Visits δ β).Infinite}
  | 0 => ⟨[], by simpa using Set.infinite_univ⟩
  | n + 1 =>
    let β := truePathNode h n
    ⟨β.val ++ [(h β.val β.property).choose], (h β.val β.property).choose_spec.1⟩

/-- The **true path**: the liminf outcome of its `n`th node. -/
noncomputable def truePath (h : HasLiminfs δ) (n : ℕ) : O :=
  (h (truePathNode h n).val (truePathNode h n).property).choose

/-- The `n`th node of the true path: its first `n` outcomes. -/
noncomputable def node (h : HasLiminfs δ) (n : ℕ) : List O := Stream'.take n (truePath h)

variable (h : HasLiminfs δ)

@[simp] theorem node_zero : node h 0 = [] := Stream'.take_zero _

theorem node_succ (n : ℕ) : node h (n + 1) = node h n ++ [truePath h n] := Stream'.take_succ' n

@[simp] theorem length_node (n : ℕ) : (node h n).length = n := Stream'.length_take n _

/-- **The true path is a single branch**: its nodes form a chain under the prefix order. -/
theorem node_prefix_node {m n : ℕ} (hmn : m ≤ n) : node h m <+: node h n :=
  Stream'.take_prefix_take_left _ _ _ hmn

/-- The recursion defining the true path builds its nodes. -/
private theorem val_truePathNode (n : ℕ) : (truePathNode h n).val = node h n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [node_succ, ← ih]; rfl

/-- **Nodes of the true path are visited infinitely often.** -/
theorem infinite_visits_node (n : ℕ) : (Visits δ (node h n)).Infinite :=
  val_truePathNode h n ▸ (truePathNode h n).property

/-- The true path follows the liminf outcome at each of its nodes. -/
theorem isLiminfOutcome_truePath (n : ℕ) : IsLiminfOutcome δ (node h n) (truePath h n) :=
  val_truePathNode h n ▸ (h _ (truePathNode h n).property).choose_spec

/-- A prefix of a node of the true path is the node of the true path of its length. -/
theorem eq_node_of_prefix {β : List O} {n : ℕ} (hβ : β <+: node h n) :
    β = node h β.length := by
  have hle : β.length ≤ n := by simpa using hβ.length_le
  exact (List.prefix_of_prefix_length_le hβ (node_prefix_node h hle) (by simp)).eq_of_length
    (by simp)

/-- A stage passing through a node that branches left off the `n`th node of the true path passes
left of the true path at some node above the `n`th. -/
theorem exists_mem_leftVisits_node {η : List O} {o o' : O} {n s : ℕ} (hlt : o' < o)
    (hs : η ++ [o'] <+: δ s) (hβ : η ++ [o] <+: node h n) :
    ∃ k < n, s ∈ LeftVisits δ (node h k) (truePath h k) := by
  have e := eq_node_of_prefix h hβ
  have hk : η.length < n := by have := hβ.length_le; simp at this; omega
  rw [List.length_append, List.length_singleton, node_succ] at e
  obtain ⟨hη, ho⟩ := List.append_inj e (by simp)
  rw [List.singleton_inj] at ho
  exact ⟨η.length, hk, o', ho ▸ hlt, hη ▸ hs⟩

/-- Only finitely many guesses lie strictly left of a node of the true path. -/
theorem finite_leftOf_node (n : ℕ) : {s | LeftOf (δ s) (node h n)}.Finite := by
  refine ((Finset.range n).finite_toSet.biUnion
    fun k _ => (isLiminfOutcome_truePath h k).2).subset ?_
  rintro s ⟨η, o, o', hlt, h₁, h₂⟩
  obtain ⟨k, hk, hs⟩ := exists_mem_leftVisits_node h hlt h₁ h₂
  exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hk)) hs

/-- `γ` lies **strictly left of the true path**: it is left of one of its nodes. -/
def LeftOfPath (γ : List O) : Prop := ∃ n, LeftOf γ (node h n)

theorem leftOfPath_iff {γ : List O} : LeftOfPath h γ ↔ ∃ n, LeftOf γ (node h n) := Iff.rfl

/-- **Nodes strictly left of the true path are visited only finitely often.** -/
theorem finite_visits_of_leftOfPath {γ : List O} (hγ : LeftOfPath h γ) :
    (Visits δ γ).Finite := by
  obtain ⟨n, hn⟩ := hγ
  exact (finite_leftOf_node h n).subset fun _ hs => hn.mono_left hs

/-- No node visited infinitely often lies strictly left of the true path. -/
theorem not_leftOfPath_of_infinite {γ : List O} (hγ : (Visits δ γ).Infinite) :
    ¬LeftOfPath h γ := fun hl => hγ (finite_visits_of_leftOfPath h hl)

end TruePath

section LinearOrder

variable [LinearOrder O] {δ : ℕ → List O} (h : HasLiminfs δ)

/-- The liminf outcome of a node of the true path is the outcome the true path takes there. -/
theorem truePath_eq_of_isLiminfOutcome {n : ℕ} {o : O} (ho : IsLiminfOutcome δ (node h n) o) :
    truePath h n = o :=
  (isLiminfOutcome_truePath h n).unique ho

/-- **The true path is the leftmost path visited infinitely often**: a node visited infinitely
often is the node of the true path of its length, or lies strictly right of it. -/
theorem eq_node_or_leftOf_node {γ : List O} (hγ : (Visits δ γ).Infinite) :
    γ = node h γ.length ∨ LeftOf (node h γ.length) γ := by
  rcases eq_or_leftOf_or_leftOf_of_length_eq (γ := γ) (β := node h γ.length) (by simp) with
    h' | h' | h'
  · exact Or.inl h'
  · exact absurd ⟨_, h'⟩ (not_leftOfPath_of_infinite h hγ)
  · exact Or.inr h'

end LinearOrder

/-! ### Initialization, restraint and injury -/

section Injury

variable [LT O]

variable (δ : ℕ → List O) in
/-- `β` is **initialized** at stage `s` when the guess `δ s` lies strictly left of `β`; the
construction then resets the parameters of `β`. -/
def InitializedAt (β : List O) (s : ℕ) : Prop := LeftOf (δ s) β

theorem initializedAt_iff {δ : ℕ → List O} {β : List O} {s : ℕ} :
    InitializedAt δ β s ↔ LeftOf (δ s) β :=
  Iff.rfl

omit [LT O] in
/-- The restraint `r β` of `β` **changes** at stage `s`: its value at `s + 1` differs from its
value at `s`. A release of the restraint is such a change; a change is not by itself an injury. -/
def RestraintChangesAt {α : Type*} (r : List O → ℕ → α) (β : List O) (s : ℕ) : Prop :=
  r β (s + 1) ≠ r β s

omit [LT O] in
theorem restraintChangesAt_iff {α : Type*} {r : List O → ℕ → α} {β : List O} {s : ℕ} :
    RestraintChangesAt r β s ↔ r β (s + 1) ≠ r β s :=
  Iff.rfl

/-- `β` is **injured** at stage `s` when the action `act s`, a node and the number it enumerates,
is taken by a node other than `β` and enumerates a number below the use `use β s` that `β`
protects. -/
def InjuredAt (act : ℕ → Option (List O × ℕ)) (use : List O → ℕ → ℕ) (β : List O) (s : ℕ) :
    Prop :=
  ∃ γ x, act s = some (γ, x) ∧ γ ≠ β ∧ x < use β s

omit [LT O] in
theorem injuredAt_iff {act : ℕ → Option (List O × ℕ)} {use : List O → ℕ → ℕ} {β : List O}
    {s : ℕ} : InjuredAt act use β s ↔ ∃ γ x, act s = some (γ, x) ∧ γ ≠ β ∧ x < use β s :=
  Iff.rfl

/-- **Restraint protects against nodes to the right.** If the node acting at stage `s` enumerates
above its own restraint and lies strictly right of `β`, and every node strictly right of `β`
restrains at least the use of `β`, then `β` is not injured at stage `s`. -/
theorem not_injuredAt_of_leftOf {act : ℕ → Option (List O × ℕ)} {use r : List O → ℕ → ℕ}
    {β : List O} {s : ℕ} (hact : ∀ γ x, act s = some (γ, x) → r γ s < x)
    (hr : ∀ γ, LeftOf β γ → use β s ≤ r γ s)
    (hright : ∀ γ x, act s = some (γ, x) → LeftOf β γ) : ¬InjuredAt act use β s := by
  rintro ⟨γ, x, hs, -, hx⟩
  have := hr γ (hright γ x hs)
  have := hact γ x hs
  omega

variable {δ : ℕ → List O} (h : HasLiminfs δ)

/-- **A node of the true path is initialized only finitely often.** -/
theorem finite_initializedAt_node (n : ℕ) : {s | InitializedAt δ (node h n) s}.Finite :=
  finite_leftOf_node h n

/-- **Restraint stabilizes on the true path**, when it changes only at stages that initialize the
node: if `r β (s + 1) ≠ r β s` only when the guess `δ (s + 1)` lies left of `β`, then `r β` is
eventually constant. -/
theorem eventuallyConst_restraint {α : Type*} {r : List O → ℕ → α} (n : ℕ)
    (hr : ∀ s, RestraintChangesAt r (node h n) s → InitializedAt δ (node h n) (s + 1)) :
    Filter.EventuallyConst (r (node h n)) Filter.atTop := by
  obtain ⟨N, hN⟩ :=
    ((finite_initializedAt_node h n).preimage Nat.succ_injective.injOn).bddAbove
  refine Filter.eventuallyConst_atTop_nat.2 ⟨N + 1, fun s hs => ?_⟩
  by_contra hne
  have := hN (hr s hne)
  omega

/-- **Nodes left of a node of the true path act only finitely often**, when every action is taken
by a node on the guess of its stage. In particular a node of the true path is injured from the left
only finitely often. -/
theorem finite_act_leftOf_node {act : ℕ → Option (List O × ℕ)}
    (hact : ∀ s γ x, act s = some (γ, x) → γ <+: δ s) (n : ℕ) :
    {s | ∃ γ x, act s = some (γ, x) ∧ LeftOf γ (node h n)}.Finite :=
  (finite_initializedAt_node h n).subset fun _ ⟨γ, x, hs, hl⟩ => hl.mono_left (hact _ γ x hs)

end Injury

/-! ### Checks

The outcomes of a negative requirement in Miller's tree are ordered `∞ < ⋯ < 2 < 1 < 0`. The finite
outcomes are modelled here by `ℕᵒᵈ`, and all of them together with `∞` by `WithBot ℕᵒᵈ`, with `⊥`
for `∞`. -/

section Checks

open OrderDual

/-- **The finiteness of the left visits is needed.** With the root's outcomes `0, 1, 0, 2, 0, 3, …`
in the order `⋯ < 2 < 1 < 0`, the only outcome taken infinitely often is `0`, yet infinitely many
guesses lie left of it, so the root has no liminf outcome. -/
theorem not_hasLiminfs_alternating :
    let δ : ℕ → List ℕᵒᵈ := fun s => if Even s then [toDual 0] else [toDual (s / 2 + 1)]
    (Visits δ [toDual 0]).Infinite ∧ (∀ o ≠ toDual 0, (Visits δ [o]).Finite) ∧
      (LeftVisits δ [] (toDual 0)).Infinite ∧ ¬HasLiminfs δ := by
  intro δ
  have hvis : ∀ o s, s ∈ Visits δ [o] ↔
      o = if Even s then toDual 0 else toDual (s / 2 + 1) := by
    intro o s
    by_cases he : Even s <;> simp [δ, he]
  have h1 : (Visits δ [toDual 0]).Infinite :=
    (Nat.frequently_atTop_iff_infinite.1 Nat.frequently_even).mono fun s hs =>
      (hvis _ s).2 (by simp [show Even s from hs])
  have h2 : ∀ o ≠ toDual 0, (Visits δ [o]).Finite := by
    intro o ho
    refine Set.Subsingleton.finite fun s hs t ht => ?_
    rw [hvis] at hs ht
    by_cases hse : Even s
    · simp only [hse, ↓reduceIte] at hs; exact absurd hs ho
    by_cases hte : Even t
    · simp only [hte, ↓reduceIte] at ht; exact absurd ht ho
    simp only [hse, hte, ↓reduceIte] at hs ht
    have := toDual_inj.1 (hs.symm.trans ht)
    rw [Nat.not_even_iff_odd] at hse hte
    obtain ⟨a, rfl⟩ := hse
    obtain ⟨b, rfl⟩ := hte
    omega
  have h3 : (LeftVisits δ [] (toDual 0)).Infinite :=
    (Nat.frequently_atTop_iff_infinite.1 Nat.frequently_odd).mono fun s hs =>
      ⟨toDual (s / 2 + 1), toDual_lt_toDual.2 (by omega), by simp [δ, Nat.not_even_iff_odd.2 hs]⟩
  refine ⟨h1, h2, h3, fun h => ?_⟩
  obtain ⟨o, ho⟩ := h [] (by simpa using Set.infinite_univ)
  by_cases he : o = toDual 0
  · subst he; exact h3 ho.2
  · exact ho.1 (by simpa using h2 o he)

/-- **The hypothesis `HasLiminfs` is needed.** With the root's outcomes `0, 1, 2, …`, each taken
once, no outcome is visited infinitely often: the order `∞ < ⋯ < 1 < 0` is not well-founded, and its
order-theoretic liminf `∞` is never visited. -/
theorem not_hasLiminfs_increasing :
    ¬HasLiminfs (fun s => [((toDual s : ℕᵒᵈ) : WithBot ℕᵒᵈ)]) := by
  intro h
  obtain ⟨o, ho, -⟩ := h [] (by simpa using Set.infinite_univ)
  refine ho (Set.Subsingleton.finite fun s hs t ht => ?_)
  simp only [List.nil_append, mem_visits, List.cons_prefix_cons, List.nil_prefix,
    and_true] at hs ht
  simpa using hs.symm.trans ht

/-- **Nodes right of the true path may be initialized infinitely often.** At stage `s` the guess
is `⟨∞, ∞, …, ∞⟩` if `s` is even and `⟨0, ∞, …, ∞⟩` if `s` is odd, of length `s + 1`. Every node
visited infinitely often has liminf outcome `∞`, so the true path passes through `⟨∞⟩`; yet the node
`⟨0⟩`, to its right, is visited and initialized at infinitely many stages. -/
theorem infinite_initializedAt_right :
    let δ : ℕ → List (WithBot ℕᵒᵈ) := fun s =>
      (if Even s then ⊥ else ((toDual 0 : ℕᵒᵈ) : WithBot ℕᵒᵈ)) :: List.replicate s ⊥
    ∃ h : HasLiminfs δ, LeftOf (node h 1) [((toDual 0 : ℕᵒᵈ) : WithBot ℕᵒᵈ)] ∧
      (Visits δ [((toDual 0 : ℕᵒᵈ) : WithBot ℕᵒᵈ)]).Infinite ∧
      {s | InitializedAt δ [((toDual 0 : ℕᵒᵈ) : WithBot ℕᵒᵈ)] s}.Infinite := by
  intro δ
  have hev := Nat.frequently_atTop_iff_infinite.1 Nat.frequently_even
  have hodd := Nat.frequently_atTop_iff_infinite.1 Nat.frequently_odd
  have hbot : ∀ β, (Visits δ β).Infinite → IsLiminfOutcome δ β ⊥ := by
    intro β hβ
    refine ⟨?_, Set.finite_empty.subset fun s ⟨o', hlt, _⟩ => absurd hlt not_lt_bot⟩
    rcases β with _ | ⟨a, β⟩
    · exact hev.mono fun s hs => by simp [δ, show Even s from hs]
    · refine (hβ.sdiff (Set.finite_lt_nat (β.length + 1))).mono fun s hs => ?_
      obtain ⟨hs, hle⟩ := hs
      simp only [mem_visits, δ, List.cons_append, List.cons_prefix_cons, List.prefix_replicate_iff,
        Set.mem_ofPred_eq, not_lt] at hs hle ⊢
      refine ⟨hs.1, by simpa using hle, ?_⟩
      rw [List.length_append, List.length_singleton, List.replicate_succ', ← hs.2.2]
  have h : HasLiminfs δ := fun β hβ => ⟨⊥, hbot β hβ⟩
  have h0 : truePath h 0 = ⊥ :=
    truePath_eq_of_isLiminfOutcome h (hbot _ (by simpa using Set.infinite_univ))
  refine ⟨h, ⟨[], _, ⊥, WithBot.bot_lt_coe _, by simp [node_succ, h0], List.prefix_refl _⟩,
    hodd.mono fun s hs => ?_, hev.mono fun s hs => ?_⟩
  · simp [δ, Nat.not_even_iff_odd.2 hs]
  · exact ⟨[], _, ⊥, WithBot.bot_lt_coe _, by simp [δ, show Even s from hs], List.prefix_refl _⟩

end Checks

end TauCeti.TruePath
