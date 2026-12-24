/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Finite.List

/-!
# The rooted `b`-ary tree

The rooted `b`-ary tree `TauCeti.kAryTree b` has as vertices the words `List (Fin b)` over the
alphabet `Fin b`. Its root is the empty word `[]`, and the children of a word `u` are the `b` words
`u ++ [i]`, so that the words of length `n` form generation `n`. Its edges are the pairs
`s(u, u ++ [i])`, and distinct pairs `(u, i)` give distinct edges.

A subgraph `H` of the tree, such as the graph of open edges of a percolation configuration, reaches
a word `w` from the root exactly when it contains the `|w|` edges of the path from the root to `w`,
the edges between consecutive prefixes of `w`. Consequently the vertices reached from the root are
closed under taking prefixes, and the connected component of the root in `H` is infinite exactly
when `H` reaches words of every length from the root. These are the facts that turn the open
cluster of the root in percolation on the tree into a branching process.

## Main definitions

* `TauCeti.kAryTree b`: the rooted `b`-ary tree on `List (Fin b)`.

## Main results

* `TauCeti.kAryTree_adj`: two words are adjacent exactly when one is a child of the other.
* `TauCeti.mem_edgeSet_kAryTree`: the edges are the pairs `s(u, u ++ [i])`.
* `TauCeti.injective_sym2Mk_append_singleton`: the pair `(u, i)` is determined by the edge
  `s(u, u ++ [i])`.
* `TauCeti.reachable_nil_iff_of_le_kAryTree`: a subgraph of the tree reaches `w` from the root
  exactly when it contains every edge between consecutive prefixes of `w`.
* `SimpleGraph.Reachable.take_of_le_kAryTree`: the words reached from the root by a subgraph of
  the tree are closed under taking prefixes.
* `TauCeti.supp_infinite_iff_of_le_kAryTree`: the connected component of the root in a subgraph of
  the tree is infinite exactly when it contains words of every length.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press (2016),
  Chapter 5, §5.2.
-/

public section

open SimpleGraph

namespace TauCeti

variable {b : ℕ}

/-- The rooted `b`-ary tree on the words over `Fin b`, with root `[]`: the children of a word `u`
are the words `u ++ [i]`. -/
def kAryTree (b : ℕ) : SimpleGraph (List (Fin b)) :=
  SimpleGraph.fromRel fun u w ↦ ∃ i, w = u ++ [i]

/-- Two words are adjacent in the `b`-ary tree exactly when one is a child of the other. -/
theorem kAryTree_adj {u w : List (Fin b)} :
    (kAryTree b).Adj u w ↔ (∃ i, w = u ++ [i]) ∨ ∃ i, u = w ++ [i] := by
  rw [kAryTree, fromRel_adj, and_iff_right_iff_imp]
  rintro (⟨i, rfl⟩ | ⟨i, rfl⟩) h
  · simpa using congrArg List.length h
  · simpa using congrArg List.length h.symm

/-- A word is adjacent to each of its children. -/
@[simp]
theorem kAryTree_adj_append_singleton (u : List (Fin b)) (i : Fin b) :
    (kAryTree b).Adj u (u ++ [i]) :=
  kAryTree_adj.2 (.inl ⟨i, rfl⟩)

/-- The edges of the `b`-ary tree are the pairs `s(u, u ++ [i])`. -/
theorem mem_edgeSet_kAryTree {e : Sym2 (List (Fin b))} :
    e ∈ (kAryTree b).edgeSet ↔ ∃ u i, s(u, u ++ [i]) = e := by
  induction e using Sym2.ind with
  | _ v w =>
    rw [mem_edgeSet, kAryTree_adj]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨v, i, rfl⟩
      · exact ⟨w, i, Sym2.eq_swap⟩
    · rintro ⟨u, i, h⟩
      rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl ⟨i, rfl⟩
      · exact .inr ⟨i, rfl⟩

/-- The pair `(u, i)` is determined by the edge `s(u, u ++ [i])` joining `u` to its child
`u ++ [i]`. -/
theorem injective_sym2Mk_append_singleton :
    Function.Injective fun x : List (Fin b) × Fin b ↦ s(x.1, x.1 ++ [x.2]) := by
  rintro ⟨u, i⟩ ⟨v, j⟩ h
  rcases Sym2.eq_iff.1 h with ⟨rfl, h⟩ | ⟨h₁, h₂⟩
  · exact Prod.ext rfl (List.append_singleton_inj.1 h).2
  · have h₁ := congrArg List.length h₁
    have h₂ := congrArg List.length h₂
    simp only [List.length_append, List.length_singleton] at h₁ h₂
    omega

/-- A subgraph of the `b`-ary tree reaches a word `w` from the root exactly when it contains
each edge between consecutive prefixes of `w`, that is, every edge of the path from the root
to `w`. -/
theorem reachable_nil_iff_of_le_kAryTree {H : SimpleGraph (List (Fin b))} (hH : H ≤ kAryTree b)
    {w : List (Fin b)} :
    H.Reachable [] w ↔ ∀ j < w.length, H.Adj (w.take j) (w.take (j + 1)) := by
  constructor
  · intro h
    rw [reachable_iff_reflTransGen] at h
    induction h with
    | refl => simp
    | @tail v v' _ hadj ih =>
      rcases kAryTree_adj.1 (hH hadj) with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · intro j hj
        rw [List.length_append, List.length_singleton] at hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · rw [List.take_append_of_le_length hj.le, List.take_append_of_le_length hj]
          exact ih j hj
        · rw [List.take_append_of_le_length le_rfl, List.take_length]
          simpa [List.take_of_length_le] using hadj
      · intro j hj
        have hj' : j + 1 ≤ v'.length := Nat.succ_le_of_lt hj
        rw [← List.take_append_of_le_length (l₂ := [i]) hj.le,
          ← List.take_append_of_le_length (l₂ := [i]) hj']
        exact ih j (by simp; omega)
  · intro h
    have key : ∀ k ≤ w.length, H.Reachable [] (w.take k) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih => exact (ih (by omega)).trans (h k (by omega)).reachable
    simpa using key w.length le_rfl

/-- The words reached from the root by a subgraph of the `b`-ary tree are closed under taking
prefixes. -/
theorem _root_.SimpleGraph.Reachable.take_of_le_kAryTree {H : SimpleGraph (List (Fin b))}
    (hH : H ≤ kAryTree b) {w : List (Fin b)} (h : H.Reachable [] w) (j : ℕ) :
    H.Reachable [] (w.take j) := by
  rw [reachable_nil_iff_of_le_kAryTree hH] at h ⊢
  intro k hk
  simp only [List.length_take, lt_min_iff] at hk
  rw [List.take_take, List.take_take, min_eq_left hk.1.le, min_eq_left (by omega)]
  exact h k hk.2

/-- The connected component of the root in a subgraph of the `b`-ary tree is infinite exactly
when the subgraph reaches words of every length from the root. -/
theorem supp_infinite_iff_of_le_kAryTree {H : SimpleGraph (List (Fin b))}
    (hH : H ≤ kAryTree b) :
    (H.connectedComponentMk []).supp.Infinite ↔
      ∀ n, ∃ w : List (Fin b), w.length = n ∧ H.Reachable [] w := by
  have hmem (w : List (Fin b)) : w ∈ (H.connectedComponentMk []).supp ↔ H.Reachable [] w := by
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    exact ⟨Reachable.symm, Reachable.symm⟩
  constructor
  · intro hinf n
    by_contra hn
    push Not at hn
    refine hinf ((List.finite_length_lt (Fin b) n).subset fun w hw ↦ ?_)
    rw [hmem] at hw
    by_contra hlt
    have hle : n ≤ w.length := not_lt.1 hlt
    exact hn _ (by simp [hle]) (hw.take_of_le_kAryTree hH n)
  · intro h
    choose f hlen hf using h
    refine Set.infinite_of_injective_forall_mem (f := f) (fun m n hmn ↦ ?_)
      fun n ↦ (hmem _).2 (hf n)
    rw [← hlen m, ← hlen n, hmn]

end TauCeti
