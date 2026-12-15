/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import Mathlib.Combinatorics.SimpleGraph.Finsubgraph
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.Degree

/-!
# Colouring graphs of bounded degeneracy

The Szekeres–Wilf deletion argument colours a graph with `k + 1` colours whenever every
nonempty finite set of vertices contains a vertex with at most `k` neighbours in that set.
In particular, a finite graph admits a colouring with one more colour than its maximum degree.
The argument is the greedy extension `SimpleGraph.exists_extend_of_forall_exists_card_add_card_lt`
of a colouring that is already proper on a finite set `t` to a further finite set `s`:
it succeeds when every nonempty `r ⊆ s` has a vertex whose neighbours in `r`, together with the
colours on its neighbours in `t`, number fewer than the colours. For a preconnected graph whose
degrees are at most `k`, it colours with `k` colours every finite set of vertices that misses a
vertex (`SimpleGraph.Preconnected.exists_coloring_on_of_notMem`). When deleting `t` leaves a
preconnected graph whose degrees are at most `k`, every nonempty set that is disjoint from `t` and
misses a vertex outside `t` has a vertex as required, with `k` colours
(`SimpleGraph.exists_card_filter_adj_add_card_image_lt`).

See Bondy–Murty, *Graph Theory with Applications*, Exercise 8.1.5 and Corollary 8.1.2,
and Diestel, *Graph Theory*, Proposition 5.2.2.
Mathlib's compactness theorem `SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom`
extends the finite colouring argument to arbitrary vertex types.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}

variable {G} in
/-- Greedy extension of a partial colouring. Let `f₀` be proper on a finite set `t`, and let `s`
be a finite set. Suppose every nonempty `r ⊆ s` contains a vertex whose neighbours in `r`,
together with the colours `f₀` gives its neighbours in `t`, number fewer than the colours. Then
`f₀` can be changed on `s` so that it becomes proper on `s ∪ t`. -/
theorem exists_extend_of_forall_exists_card_add_card_lt [DecidableEq V] {α : Type*} [Fintype α]
    [DecidableEq α] {t : Finset V} {f₀ : V → α}
    (hf₀ : ∀ ⦃v w⦄, v ∈ t → w ∈ t → G.Adj v w → f₀ v ≠ f₀ w) {s : Finset V}
    (h : ∀ r ⊆ s, r.Nonempty → ∃ v ∈ r,
      #{w ∈ r | G.Adj v w} + #({w ∈ t | G.Adj v w}.image f₀) < Fintype.card α) :
    ∃ f : V → α, (∀ v ∉ s, f v = f₀ v) ∧
      ∀ ⦃v w⦄, v ∈ s ∪ t → w ∈ s ∪ t → G.Adj v w → f v ≠ f w := by
  classical
  -- Colour the vertices of `s` one at a time, by strong induction on the set still to colour.
  suffices ∀ r ⊆ s, ∃ f : V → α, (∀ v ∉ r, f v = f₀ v) ∧
      ∀ ⦃v w⦄, v ∈ r ∪ t → w ∈ r ∪ t → G.Adj v w → f v ≠ f w from this s subset_rfl
  intro r
  induction r using Finset.strongInduction with
  | H r ih =>
  intro hrs
  by_cases hr : r.Nonempty
  · obtain ⟨v, hv, hcard⟩ := h r hrs hr
    obtain ⟨f, hf₀f, hf⟩ := ih (r.erase v) (erase_ssubset hv) ((erase_subset v r).trans hrs)
    -- The colours forbidden at `v`: those of its neighbours in `r` and in `t`.
    have hlt : #({w ∈ r | G.Adj v w}.image f ∪ {w ∈ t | G.Adj v w}.image f₀) <
        #(univ : Finset α) :=
      (card_union_le _ _).trans_lt <| (Nat.add_le_add_right card_image_le _).trans_lt <| by
        simpa using hcard
    obtain ⟨c, -, hc⟩ := exists_mem_notMem_of_card_lt_card hlt
    simp only [mem_union, mem_image, mem_filter, not_or, not_exists, not_and] at hc
    have hne : ∀ w ∈ r ∪ t, G.Adj v w → c ≠ f w := by
      intro w hw hvw hcw
      by_cases hwr : w ∈ r
      · exact hc.1 w ⟨hwr, hvw⟩ hcw.symm
      · -- A neighbour in `t` outside `r` keeps its colour under `f₀`.
        have hwt : w ∈ t := (mem_union.1 hw).resolve_left hwr
        exact hc.2 w ⟨hwt, hvw⟩ (hcw.trans (hf₀f w fun h ↦ hwr (mem_of_mem_erase h))).symm
    refine ⟨Function.update f v c, fun w hw ↦ ?_, fun a b ha hb hab ↦ ?_⟩
    · rw [Function.update_of_ne (ne_of_mem_of_not_mem hv hw).symm]
      exact hf₀f w fun h ↦ hw (mem_of_mem_erase h)
    · have hmem : ∀ z ∈ r ∪ t, z ≠ v → z ∈ r.erase v ∪ t := fun z hz hzv ↦ by
        rcases mem_union.1 hz with hz | hz
        exacts [mem_union_left _ (mem_erase.2 ⟨hzv, hz⟩), mem_union_right _ hz]
      by_cases hav : a = v
      · subst a
        rw [Function.update_self, Function.update_of_ne hab.ne.symm]
        exact hne b hb hab
      · by_cases hbv : b = v
        · subst b
          rw [Function.update_self, Function.update_of_ne hav]
          exact (hne a ha hab.symm).symm
        · rw [Function.update_of_ne hav, Function.update_of_ne hbv]
          exact hf (hmem a ha hav) (hmem b hb hbv) hab
  · refine ⟨f₀, fun _ _ ↦ rfl, fun a b ha hb hab ↦ hf₀ ?_ ?_ hab⟩ <;>
      simp_all [not_nonempty_iff_eq_empty]

variable {G} in
omit [DecidableRel G.Adj] in
/-- Let deleting a finite set `t` of vertices leave a preconnected graph whose degrees, in `G`, are
at most `k`. If a nonempty set `r` disjoint from `t` misses a vertex outside `t`, then some vertex
of `r` has fewer than `k` neighbours in `r` and colours `f₀` on its neighbours in `t` together. -/
theorem exists_card_filter_adj_add_card_image_lt [DecidableRel G.Adj] [G.LocallyFinite]
    {α : Type*} [DecidableEq α] (f₀ : V → α) (hk : ∀ v, G.degree v ≤ k) {t r : Finset V}
    (hG : (G.induce (t : Set V)ᶜ).Preconnected) (hrt : Disjoint r t) {a b : V} (ha : a ∈ r)
    (hbt : b ∉ t) (hbr : b ∉ r) :
    ∃ x ∈ r, #{z ∈ r | G.Adj x z} + #({z ∈ t | G.Adj x z}.image f₀) < k := by
  classical
  obtain ⟨x, hx, y, hy, hxy⟩ := hG.exists_adj_of_mem_of_notMem
    (a := ⟨a, Finset.disjoint_left.1 hrt ha⟩) (b := ⟨b, hbt⟩) (s := {z | z.val ∈ r}) ha hbr
  have hyt : y.val ∉ r ∪ t := by
    simpa [not_or] using ⟨hy, y.property⟩
  refine ⟨x, hx, ?_⟩
  calc #{z ∈ r | G.Adj x z} + #({z ∈ t | G.Adj x z}.image f₀)
      ≤ #{z ∈ r ∪ t | G.Adj x z} := by
        rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hrt)]
        exact Nat.add_le_add_left card_image_le _
    _ < G.degree x := card_filter_adj_lt_degree hxy hyt
    _ ≤ k := hk _

variable {G} in
/-- The Szekeres–Wilf bound: if every nonempty finite vertex set contains a vertex with at most
`k` neighbours in that set, then the graph is colourable with `k + 1` colours. -/
theorem colorable_succ_of_forall_exists_card_le
    (h : ∀ s : Finset V, s.Nonempty → ∃ v ∈ s, #{w ∈ s | G.Adj v w} ≤ k) :
    G.Colorable (k + 1) := by
  classical
  apply nonempty_hom_of_forall_finite_subgraph_hom
  intro H hH
  have hex := exists_extend_of_forall_exists_card_add_card_lt (t := ∅)
    (f₀ := fun _ ↦ (0 : Fin (k + 1))) (s := hH.toFinset) (by simp) fun r _ hr ↦ by
      obtain ⟨v, hv, hdegree⟩ := h r hr
      exact ⟨v, hv, by simpa using Nat.lt_succ_of_le hdegree⟩
  let f := Classical.choose hex
  have hf := (Classical.choose_spec hex).2
  exact Coloring.mk (fun v ↦ f v) fun {v w} hvw ↦
    hf (by simp) (by simp) (H.coe_adj_sub v w hvw)

/-- A finite simple graph is colourable with one more colour than its maximum degree. -/
theorem colorable_maxDegree_add_one [Fintype V] : G.Colorable (G.maxDegree + 1) :=
  colorable_succ_of_forall_exists_card_le fun s ⟨v, hv⟩ ↦
    ⟨v, hv, (card_filter_adj_le_degree v s).trans (G.degree_le_maxDegree v)⟩

variable {G} in
omit [DecidableRel G.Adj] in
/-- In a preconnected graph whose degrees are at most `k`, with `k` positive, every finite set of
vertices that misses some vertex can be coloured properly with `k` colours. -/
theorem Preconnected.exists_coloring_on_of_notMem [G.LocallyFinite]
    (hG : G.Preconnected) (hk : ∀ v, G.degree v ≤ k) (hk0 : 0 < k) {s : Finset V} {c : V}
    (hc : c ∉ s) : ∃ f : V → Fin k, ∀ ⦃v w⦄, v ∈ s → w ∈ s → G.Adj v w → f v ≠ f w := by
  classical
  obtain ⟨f, -, hf⟩ := exists_extend_of_forall_exists_card_add_card_lt (t := ∅)
    (f₀ := fun _ ↦ (⟨0, hk0⟩ : Fin k)) (s := s) (by simp) fun r hrs hr ↦ by
      obtain ⟨v, hv, hlt⟩ := hG.exists_card_filter_adj_lt_of_notMem hk hr fun h ↦ hc (hrs h)
      exact ⟨v, hv, by simpa using hlt⟩
  exact ⟨f, fun v w hv hw ↦ hf (by simpa using hv) (by simpa using hw)⟩

end SimpleGraph
