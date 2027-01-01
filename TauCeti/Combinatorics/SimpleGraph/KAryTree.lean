/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Data.List.TakeDrop
import TauCeti.SetTheory.Descriptive.Tree

/-!
# The rooted `b`-ary tree

The rooted `b`-ary tree `TauCeti.kAryTree b` lives on the words over `Fin b`: its root is the empty
word `[]` and the children of a word `u` are the words `u ++ [i]`.

For words over any alphabet `α`, a set `ω` of pairs `(u, i)` selects, for every word `u`, which of
the edges from `u` to its children `u ++ [i]` are kept. A word is *open* for `ω`
(`TauCeti.IsOpenWord ω w`) when every edge on its path from the root is kept. In a subgraph of the
tree, the words joined to the root are exactly the open words for the set of edges of the subgraph.
Over a finite alphabet, there are infinitely many open words exactly when there are open words of
every length.

## Main definitions

* `TauCeti.kAryTree b`: the rooted `b`-ary tree on `List (Fin b)`.
* `TauCeti.IsOpenWord ω w`: every edge on the path from the root to `w` lies in `ω`.

## Main results

* `TauCeti.reachable_nil_iff_isOpenWord`: in a subgraph of the tree, a word is joined to the root
  exactly when the edges on its path from the root are present.
* `TauCeti.supp_connectedComponentMk_nil_eq`: in a subgraph of the tree, the connected component
  of the root is the set of open words.
* `TauCeti.infinite_setOf_isOpenWord_iff`: over a finite alphabet, there are infinitely many open
  words exactly when there are open words of every length.
-/

public section

open Set

namespace TauCeti

/-- The rooted `b`-ary tree on the words over `Fin b`: its root is the empty word `[]`, and the
children of a word `u` are the words `u ++ [i]`. -/
def kAryTree (b : ℕ) : SimpleGraph (List (Fin b)) :=
  SimpleGraph.fromRel fun u w ↦ ∃ i, w = u ++ [i]

variable {b : ℕ}

/-- Two words are adjacent in the `b`-ary tree exactly when one is a child of the other. -/
@[simp]
theorem kAryTree_adj {u w : List (Fin b)} :
    (kAryTree b).Adj u w ↔ (∃ i, w = u ++ [i]) ∨ ∃ i, u = w ++ [i] := by
  rw [kAryTree, SimpleGraph.fromRel_adj, and_iff_right_iff_imp]
  rintro (⟨i, rfl⟩ | ⟨i, rfl⟩) h <;> simpa using congrArg List.length h

variable {α : Type*}

/-- A word `w` is *open* for a set `ω` of pairs `(u, i)` when, for every proper prefix `u` of `w`
followed in `w` by the letter `i`, the pair `(u, i)` lies in `ω`. -/
def IsOpenWord (ω : Set (List α × α)) (w : List α) : Prop :=
  ∀ k (hk : k < w.length), (w.take k, w[k]) ∈ ω

/-- A word is open exactly when each of its proper prefixes `w.take k`, followed by the letter
`w[k]`, gives a pair in `ω`. -/
theorem isOpenWord_iff {ω : Set (List α × α)} {w : List α} :
    IsOpenWord ω w ↔ ∀ k (hk : k < w.length), (w.take k, w[k]) ∈ ω :=
  Iff.rfl

namespace IsOpenWord

variable {ω : Set (List α × α)} {w : List α}

/-- The root is open. -/
@[simp]
theorem nil : IsOpenWord ω [] := fun _ hk ↦ absurd hk (Nat.not_lt_zero _)

/-- The child `u ++ [i]` is open exactly when `u` is open and `(u, i) ∈ ω`. -/
@[simp]
theorem append_singleton_iff {u : List α} {i : α} :
    IsOpenWord ω (u ++ [i]) ↔ IsOpenWord ω u ∧ (u, i) ∈ ω := by
  rw [isOpenWord_iff, isOpenWord_iff]
  exact List.forall_take_getElem_append_singleton_iff (P := fun u i ↦ (u, i) ∈ ω)

/-- Every prefix of an open word is open. -/
theorem take (h : IsOpenWord ω w) (m : ℕ) : IsOpenWord ω (w.take m) :=
  isOpenWord_iff.2 <| List.forall_take_getElem_take (P := fun u i ↦ (u, i) ∈ ω)
    (isOpenWord_iff.1 h) m

end IsOpenWord

/-- In a subgraph of the `b`-ary tree, a word is joined to the root by a walk exactly when every
edge from a proper prefix of it to the next prefix is present. -/
theorem reachable_nil_iff_isOpenWord {G : SimpleGraph (List (Fin b))} (hG : G ≤ kAryTree b)
    {w : List (Fin b)} : G.Reachable [] w ↔ IsOpenWord {x | G.Adj x.1 (x.1 ++ [x.2])} w := by
  constructor
  · rintro ⟨q⟩
    suffices ∀ v x, G.Walk v x → IsOpenWord {x | G.Adj x.1 (x.1 ++ [x.2])} v →
        IsOpenWord {x | G.Adj x.1 (x.1 ++ [x.2])} x from this _ _ q .nil
    intro v x q
    induction q with
    | nil => exact id
    | cons hadj _ ih =>
      intro hv
      refine ih ?_
      rcases kAryTree_adj.1 (hG hadj) with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact IsOpenWord.append_singleton_iff.2 ⟨hv, hadj⟩
      · exact (IsOpenWord.append_singleton_iff.1 hv).1
  · intro h
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton u i ih =>
      obtain ⟨hu, hi⟩ := IsOpenWord.append_singleton_iff.1 h
      exact (ih hu).trans hi.reachable

/-- In a subgraph of the `b`-ary tree, the connected component of the root consists of the open
words for the set of edges of the subgraph. -/
theorem supp_connectedComponentMk_nil_eq {G : SimpleGraph (List (Fin b))} (hG : G ≤ kAryTree b) :
    (G.connectedComponentMk []).supp = {w | IsOpenWord {x | G.Adj x.1 (x.1 ++ [x.2])} w} :=
  Set.ext fun _ ↦ SimpleGraph.ConnectedComponent.mem_supp_connectedComponentMk_iff.trans
    (reachable_nil_iff_isOpenWord hG)

/-- Over a finite alphabet, the set of open words is infinite exactly when there are open words of
every length. -/
theorem infinite_setOf_isOpenWord_iff [Finite α] {ω : Set (List α × α)} :
    {w | IsOpenWord ω w}.Infinite ↔ ∀ n, {w | w.length = n ∧ IsOpenWord ω w}.Nonempty := by
  -- The open words are closed under prefixes, so they form a descriptive tree.
  let T : Descriptive.tree α :=
    ⟨{w | IsOpenWord ω w}, fun _ _ h ↦ (IsOpenWord.append_singleton_iff.1 h).1⟩
  have hT : (T : Set (List α)) = {w | IsOpenWord ω w} := rfl
  rw [← hT, Set.Infinite, Descriptive.Tree.finite_iff_exists_forall_length_notMem T]
  push Not
  simp [Set.Nonempty, ← SetLike.mem_coe, hT]

end TauCeti
