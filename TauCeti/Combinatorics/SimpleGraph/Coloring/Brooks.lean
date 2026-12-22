/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.CutVertex

import TauCeti.Combinatorics.SimpleGraph.Coloring.Degeneracy
import TauCeti.Combinatorics.SimpleGraph.Degree

/-!
# Colouring connected graphs of bounded degree with `k` colours

Every graph whose degrees are at most `k` can be coloured with `k + 1` colours
(`SimpleGraph.colorable_maxDegree_add_one`). Brooks' theorem says that one colour fewer suffices
for a connected graph that is neither complete nor an odd cycle. This file proves the three
colouring statements on which L. Lovász's proof of Brooks' theorem rests. Each of them colours a
graph whose degrees are at most `k` with `k` colours by the greedy argument of
`SimpleGraph.exists_extend_of_forall_exists_card_add_card_lt`, ordering the vertices so that each,
when it is coloured, has a neighbour that is not yet coloured or two neighbours of equal colour.

* A preconnected graph one of whose degrees is less than `k` can be coloured with `k` colours:
  colour the vertices in decreasing distance from that vertex.
* If a vertex `v` has two nonadjacent neighbours `u` and `w` such that deleting `u` and `w` leaves a
  preconnected graph, then the graph can be coloured with `k` colours: give `u` and `w` the same
  colour and colour the remaining vertices in decreasing distance from `v`.
* A preconnected finite graph with a cut vertex `x` can be coloured with `k` colours: each side
  of `x`, taken together with `x`, misses a vertex of the graph, so it can be coloured with `k`
  colours, and the two colourings can be made to agree at `x`.

Lovász shows that a connected `k`-regular graph that is not complete, with `k ≥ 3`, either has a
cut vertex or has a vertex with two neighbours as in the second statement; together with the first
statement for the graphs that are not regular, this gives Brooks' theorem for maximum degree at
least `3`.

## Main statements

* `SimpleGraph.colorable_of_preconnected_of_degree_lt`: a preconnected graph with all degrees at
  most `k`, one of them less than `k`, is `k`-colourable.
* `SimpleGraph.colorable_of_adj_of_adj_of_not_adj`: a finite graph with all degrees at most `k`
  and a vertex with two nonadjacent neighbours whose deletion leaves a preconnected graph is
  `k`-colourable.
* `SimpleGraph.colorable_of_isCutVertex`: a preconnected finite graph with all degrees at most `k`
  and a cut vertex is `k`-colourable.

## References

* L. Lovász, *Three short proofs in graph theory*, J. Combin. Theory Ser. B 19 (1975), 269–271.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

/-- A preconnected graph whose degrees are at most `k`, with some vertex of degree less than `k`,
is `k`-colourable. The vertex set may be infinite. -/
theorem colorable_of_preconnected_of_degree_lt [G.LocallyFinite] (hG : G.Preconnected)
    (hk : ∀ v, G.degree v ≤ k) {v₀ : V} (hv₀ : G.degree v₀ < k) : G.Colorable k := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt hv₀)
  refine colorable_succ_of_forall_exists_card_le fun s hs ↦ ?_
  by_cases hb : ∃ b, b ∉ s
  · obtain ⟨b, hb⟩ := hb
    obtain ⟨v, hv, hlt⟩ := hG.exists_card_filter_adj_lt_of_notMem hk hs hb
    exact ⟨v, hv, Nat.le_of_lt_succ hlt⟩
  · push Not at hb
    exact ⟨v₀, hb v₀, Nat.le_of_lt_succ <| (card_filter_adj_le_degree v₀ s).trans_lt hv₀⟩

/-- Lovász's lemma. Let the degrees of a finite graph be at most `k`, and let `v` have two
nonadjacent neighbours `u` and `w` such that deleting `u` and `w` leaves a preconnected graph.
Then the graph is `k`-colourable. -/
theorem colorable_of_adj_of_adj_of_not_adj [Fintype V] [DecidableRel G.Adj]
    (hk : ∀ v, G.degree v ≤ k) {u v w : V} (hvu : G.Adj v u) (hvw : G.Adj v w)
    (huw : ¬G.Adj u w) (hne : u ≠ w) (hG : (G.induce ({u, w}ᶜ : Set V)).Preconnected) :
    G.Colorable k := by
  classical
  set t : Finset V := {u, w}
  -- `v` has the two neighbours `u` and `w` in `t`, so `k ≥ 2`.
  have hvt : #{z ∈ tᶜ | G.Adj v z} + 2 ≤ G.degree v := by
    have ht : {z ∈ t | G.Adj v z} = t := filter_true_of_mem <| by simp [t, hvu, hvw]
    have hcard : #t = 2 := card_pair hne
    simpa [ht, hcard] using
      card_filter_adj_add_card_filter_adj_le_degree (G := G) v (disjoint_compl_left (a := t))
  have hk0 : 0 < k := by
    have := hk v
    omega
  let f₀ : V → Fin k := fun _ ↦ ⟨0, hk0⟩
  -- Each nonempty `r ⊆ tᶜ` has a vertex with fewer forbidden colours than colours.
  have hgreedy : ∀ r ⊆ tᶜ, r.Nonempty → ∃ x ∈ r, #{z ∈ r | G.Adj x z} +
      #({z ∈ t | G.Adj x z}.image f₀) < Fintype.card (Fin k) := by
    intro r hrs ⟨a, ha⟩
    rw [Fintype.card_fin]
    by_cases hb : ∃ b ∈ tᶜ, b ∉ r
    · obtain ⟨b, hbt, hbr⟩ := hb
      obtain ⟨x, hx, hlt⟩ := exists_card_filter_adj_add_card_filter_adj_lt hk
        (by rwa [coe_pair])
        (disjoint_of_subset_left hrs disjoint_compl_left) ha (mem_compl.1 hbt) hbr
      exact ⟨x, hx, (Nat.add_le_add_left card_image_le _).trans_lt hlt⟩
    · -- `r` is all of `tᶜ`; use `v`, whose neighbours `u` and `w` share a colour.
      push Not at hb
      obtain rfl : r = tᶜ := subset_antisymm hrs hb
      refine ⟨v, by simpa [t, not_or] using ⟨hvu.ne, hvw.ne⟩, ?_⟩
      have : #({z ∈ t | G.Adj v z}.image f₀) ≤ 1 :=
        card_le_one.2 fun _ ha _ hb ↦ by
          obtain ⟨_, -, rfl⟩ := mem_image.1 ha
          obtain ⟨_, -, rfl⟩ := mem_image.1 hb
          rfl
      have := hk v
      omega
  -- Give `u` and `w` the colour `0`, and colour the other vertices greedily.
  obtain ⟨f, -, hf⟩ := exists_extend_of_forall_exists_card_add_card_lt (G := G) (t := t)
    (f₀ := f₀) (s := tᶜ) (fun a b ha hb hab ↦ by
      simp only [t, mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      exacts [(hab.ne rfl).elim, (huw hab).elim, (huw hab.symm).elim, (hab.ne rfl).elim])
    hgreedy
  exact ⟨Coloring.mk f fun {a b} hab ↦ hf (by simp) (by simp) hab⟩

/-- A preconnected finite graph whose degrees are at most `k` and which has a cut vertex is
`k`-colourable. -/
theorem colorable_of_isCutVertex [Fintype V] [DecidableRel G.Adj] (hG : G.Preconnected)
    (hk : ∀ v, G.degree v ≤ k) {x : V} (hx : G.IsCutVertex x) : G.Colorable k := by
  classical
  obtain ⟨a, b, hax, hbx, -, hab⟩ := isCutVertex_iff_exists_forall_walk_mem_support.1 hx
  -- A cut vertex is not isolated, so `k ≥ 1`.
  have hk0 : 0 < k := by
    obtain ⟨y, hxy⟩ := not_forall.1 hx.not_isIsolated
    exact (G.degree_pos_iff_exists_adj x).2 ⟨y, not_not.1 hxy⟩ |>.trans_le (hk x)
  -- The side `A` of `x` containing `a`: the vertices joined to `a` by a walk avoiding `x`.
  set A : Finset V := {z | ∃ p : G.Walk a z, x ∉ p.support}
  have hbA : b ∉ A := by simpa [A] using hab
  have haA : a ∈ A := by simpa [A] using ⟨Walk.nil, by simpa using hax.symm⟩
  have hside : ∀ ⦃v w⦄, v ∈ A → G.Adj v w → w ∉ A → w = x := by
    intro v w hv hvw hw
    by_contra hwx
    obtain ⟨p, hp⟩ := by simpa [A] using hv
    exact hw (by simpa [A] using ⟨p.concat hvw, by simp [Walk.support_concat, hp, Ne.symm hwx]⟩)
  obtain ⟨f₁, hf₁⟩ := hG.exists_coloring_on_of_notMem hk hk0 (s := insert x A) (c := b)
    (by simp [hbA, hbx])
  obtain ⟨f₂, hf₂⟩ := hG.exists_coloring_on_of_notMem hk hk0 (s := Aᶜ) (c := a) (by simp [haA])
  -- Glue `f₁` on `A ∪ {x}` to `f₂` on the rest, renamed to agree with `f₁` at `x`.
  let σ := Equiv.swap (f₂ x) (f₁ x)
  have hσx : σ (f₂ x) = f₁ x := Equiv.swap_apply_left _ _
  refine ⟨Coloring.mk (fun v ↦ if v ∈ A then f₁ v else σ (f₂ v)) fun {v w} hvw ↦ ?_⟩
  by_cases hv : v ∈ A <;> by_cases hw : w ∈ A <;> simp only [hv, hw, ↓reduceIte]
  · exact hf₁ (by simp [hv]) (by simp [hw]) hvw
  · obtain rfl := hside hv hvw hw
    rw [hσx]
    exact hf₁ (by simp [hv]) (by simp) hvw
  · obtain rfl := hside hw hvw.symm hv
    rw [hσx]
    exact hf₁ (by simp) (by simp [hw]) hvw
  · exact σ.injective.ne (hf₂ (by simp [hv]) (by simp [hw]) hvw)

end SimpleGraph
