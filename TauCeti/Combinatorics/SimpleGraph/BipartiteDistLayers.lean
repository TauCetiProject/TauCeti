/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Metric

import TauCeti.Combinatorics.SimpleGraph.Bipartite.Basic
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.Metric

/-!
# Bipartiteness via breadth-first distance layers

In a simple graph `G`, the breadth-first search layers from a base vertex `s` are the level sets
`{v | G.dist s v = k}` (or `{v | G.edist s v = (k : ℕ∞)}` when restricting to the connected
component of `s`). By `SimpleGraph.Adj.diff_dist_adj`, every edge joins vertices in either the same
layer or consecutive layers.

This file develops the bipartiteness theory of breadth-first distance layers:

* **Parity and canonical bipartition:** Whenever no edge joins two vertices at the same distance
  from `s`, adjacent vertices lie in consecutive layers and have opposite distance parities, giving
  an explicit proper `2`-colouring `SimpleGraph.distParityColoring` and bipartition
  `SimpleGraph.isBipartiteWith_even_odd_dist` with no connectivity assumption. On a preconnected
  graph, this is the unique bipartition placing `s` on the left side
  (`SimpleGraph.Preconnected.eq_even_odd_dist_of_isBipartiteWith`).
* **Odd closed walks and simple odd cycles from same-layer edges:** Any edge `u - v` with `u`
  reachable from `s` and `G.dist s u = G.dist s v` closes with shortest walks from `s` to a closed
  walk at `s` of odd length `2 * G.dist s u + 1`
  (`SimpleGraph.exists_walk_odd_length_of_adj_dist_eq`) and, by cutting at a deepest common vertex
  of two shortest paths, yields a simple odd cycle through `s(u, v)` of length at most
  `2 * G.dist s u + 1` (`SimpleGraph.exists_isCycle_odd_length_le_of_adj_dist_eq`). Conversely,
  every odd closed walk at `s` traverses an intra-layer edge at distance at most half its length
  (`SimpleGraph.exists_adj_dist_eq_of_odd_walk`), yielding a bounded-radius equivalence
  (`SimpleGraph.exists_walk_odd_length_le_iff_exists_adj_dist_eq_le`).
* **Bipartiteness characterisations:** A connected (or preconnected) graph `G` is bipartite if and
  only if no edge joins two vertices at the same distance from `s`
  (`SimpleGraph.isBipartite_iff_forall_adj_dist_ne` and
  `SimpleGraph.Preconnected.isBipartite_iff_forall_adj_dist_ne`), equivalently every distance layer
  is an independent set (`SimpleGraph.Preconnected.isBipartite_iff_forall_isIndepSet_dist_eq`).
  Without global connectivity, the same criterion characterises bipartiteness of the connected
  component of `s` (`SimpleGraph.isBipartite_toSimpleGraph_connectedComponentMk_iff`), and over all
  vertices characterises bipartiteness of an arbitrary graph
  (`SimpleGraph.isBipartite_iff_forall_reachable_adj_dist_ne`).
* **Distance-preserving bipartite spanning subgraph:** Deleting all intra-layer edges from `s`
  produces the bipartite subgraph `G.between {w | Even (G.dist s w)} {w | Odd (G.dist s w)}`,
  which preserves reachability and all distances from `s`
  (`SimpleGraph.edist_between_even_odd_dist`, `SimpleGraph.dist_between_even_odd_dist`), stays
  connected when `G` is connected (`SimpleGraph.Connected.between_even_odd_dist`), and equals `G`
  precisely when `G` is bipartite (`SimpleGraph.Preconnected.between_even_odd_dist_eq_self_iff`).

## Main declarations

* `SimpleGraph.distParityColoring`: explicit `2`-colouring by distance parity when no edge lies in
  a single layer.
* `SimpleGraph.isBipartiteWith_even_odd_dist`, `SimpleGraph.isBipartite_of_forall_adj_dist_ne`:
  even/odd distance bipartition and bipartiteness from absence of same-layer edges.
* `SimpleGraph.Preconnected.eq_even_odd_dist_of_isBipartiteWith`: uniqueness of the bipartition of
  a preconnected graph placing `s` on the left side.
* `SimpleGraph.exists_walk_odd_length_of_adj_dist_eq`,
  `SimpleGraph.exists_isCycle_odd_length_le_of_adj_dist_eq`,
  `SimpleGraph.exists_adj_dist_eq_of_odd_walk`,
  `SimpleGraph.exists_walk_odd_length_le_iff_exists_adj_dist_eq_le`: quantitative correspondence
  between same-layer edges, odd closed walks, and simple odd cycles.
* `SimpleGraph.isBipartite_iff_forall_adj_dist_ne`: a connected graph is bipartite if and only if
  no edge joins two vertices at the same distance from a fixed vertex `s`.
* `SimpleGraph.isBipartite_iff_forall_reachable_adj_dist_ne`,
  `SimpleGraph.isBipartite_iff_forall_isIndepSet_edist_eq`: global characterisations for arbitrary
  (possibly disconnected) graphs.
* `SimpleGraph.edist_between_even_odd_dist`, `SimpleGraph.dist_between_even_odd_dist`,
  `SimpleGraph.Connected.between_even_odd_dist`,
  `SimpleGraph.Preconnected.between_even_odd_dist_eq_self_iff`: the distance-preserving bipartite
  spanning subgraph obtained by deleting intra-layer edges.

## References

* R. Diestel, *Graph Theory*, 6th ed., 2025, Section 1.6, Proposition 1.6.1.
-/

public section

open scoped Finset

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-! ### Pointwise distance-layer parity and independence -/

section LayerParity

/-- If adjacent vertices lie at different distances from `s`, then their distances differ by
exactly `1`. -/
theorem Adj.dist_eq_add_one_or_add_one_eq {s u v : V} (huv : G.Adj u v)
    (hne : G.dist s u ≠ G.dist s v) :
    G.dist s v = G.dist s u + 1 ∨ G.dist s u = G.dist s v + 1 := by
  rcases huv.diff_dist_adj (u := s) with h | h | h <;> omega

/-- Adjacent vertices lie at different distances from `s` if and only if their distances from `s`
differ by `1`. -/
theorem Adj.dist_ne_iff_dist_eq_add_one_or {s u v : V} (huv : G.Adj u v) :
    G.dist s u ≠ G.dist s v ↔ G.dist s v = G.dist s u + 1 ∨ G.dist s u = G.dist s v + 1 :=
  ⟨huv.dist_eq_add_one_or_add_one_eq, fun h ↦ by omega⟩

/-- If adjacent vertices lie at different distances from `s`, then one distance is even and the
other is odd. -/
theorem Adj.even_dist_iff_odd_dist {s u v : V} (huv : G.Adj u v)
    (hne : G.dist s u ≠ G.dist s v) : Even (G.dist s u) ↔ Odd (G.dist s v) := by
  rcases huv.dist_eq_add_one_or_add_one_eq hne with h | h
  · rw [h, Nat.odd_add_one, Nat.not_odd_iff_even]
  · rw [h, Nat.even_add_one, Nat.not_even_iff_odd]

/-- Adjacent vertices lie at different distances from `s` if and only if one distance is even and
the other is odd. -/
theorem Adj.dist_ne_iff_even_iff_odd {s u v : V} (huv : G.Adj u v) :
    G.dist s u ≠ G.dist s v ↔ (Even (G.dist s u) ↔ Odd (G.dist s v)) := by
  refine ⟨huv.even_dist_iff_odd_dist, fun h heq ↦ ?_⟩
  rw [heq, ← Nat.not_even_iff_odd] at h
  exact iff_not_self h

/-- Adjacent vertices lie at different distances from `s` if and only if their distances have
distinct remainders modulo `2`. -/
theorem Adj.dist_ne_iff_mod_two_ne {s u v : V} (huv : G.Adj u v) :
    G.dist s u ≠ G.dist s v ↔ G.dist s u % 2 ≠ G.dist s v % 2 := by
  rw [huv.dist_ne_iff_even_iff_odd, Nat.even_iff, Nat.odd_iff]
  omega

/-- If two adjacent vertices lie at different distances from `s`, then they are reachable from
`s` (since unreachable vertices both have junk distance `0`). -/
theorem Adj.reachable_of_dist_ne {s u v : V} (huv : G.Adj u v)
    (hne : G.dist s u ≠ G.dist s v) : G.Reachable s u := by
  by_contra hsu
  have hsv : ¬G.Reachable s v := fun h ↦ hsu (h.trans huv.symm.reachable)
  exact hne (by rw [dist_eq_zero_of_not_reachable hsu, dist_eq_zero_of_not_reachable hsv])

/-- No edge joins two vertices at the same distance from `s` if and only if every distance layer
`{v | G.dist s v = k}` is an independent set. -/
theorem forall_isIndepSet_dist_eq_iff_forall_adj_dist_ne (s : V) :
    (∀ k : ℕ, G.IsIndepSet {v | G.dist s v = k}) ↔
      ∀ u v, G.Adj u v → G.dist s u ≠ G.dist s v := by
  refine ⟨fun h u v huv hdist ↦ h (G.dist s u) rfl hdist.symm huv.ne huv, ?_⟩
  intro h k u hu v hv _ huv
  exact h u v huv (hu.trans hv.symm)

/-- Every finite extended-distance layer `{v | G.edist s v = (k : ℕ∞)}` is independent if and only
if no edge in the connected component of `s` joins vertices at equal distance from `s`. -/
theorem forall_isIndepSet_edist_eq_iff_forall_reachable_adj_dist_ne (s : V) :
    (∀ k : ℕ, G.IsIndepSet {v | G.edist s v = (k : ℕ∞)}) ↔
      ∀ u v, G.Reachable s u → G.Adj u v → G.dist s u ≠ G.dist s v := by
  constructor
  · intro h u v hsu huv hdist
    have hsv : G.Reachable s v := hsu.trans huv.reachable
    have hu : G.edist s u = (G.dist s u : ℕ∞) := hsu.coe_dist_eq_edist.symm
    have hv : G.edist s v = (G.dist s u : ℕ∞) := hdist ▸ hsv.coe_dist_eq_edist.symm
    exact h (G.dist s u) hu hv huv.ne huv
  · intro h k u hu v hv _ huv
    have hsu : G.Reachable s u := reachable_of_edist_ne_top (by rw [hu]; simp)
    have hsv : G.Reachable s v := hsu.trans huv.reachable
    have hdu : G.dist s u = k := by
      have hcast : (G.dist s u : ℕ∞) = (k : ℕ∞) := hsu.coe_dist_eq_edist.trans hu
      exact Nat.cast_injective hcast
    have hdv : G.dist s v = k := by
      have hcast : (G.dist s v : ℕ∞) = (k : ℕ∞) := hsv.coe_dist_eq_edist.trans hv
      exact Nat.cast_injective hcast
    exact h u v hsu huv (hdu.trans hdv.symm)

end LayerParity

/-! ### Explicit distance-parity colouring and canonical bipartition -/

section ParityColoring

/-- When no edge joins two vertices at the same distance from `s`, colouring each vertex by
`G.dist s v % 2` gives a proper `2`-colouring of `G` (with no connectivity assumption). -/
noncomputable def distParityColoring (G : SimpleGraph V) (s : V)
    (h : ∀ u v, G.Adj u v → G.dist s u ≠ G.dist s v) : G.Coloring (Fin 2) :=
  Coloring.mk (fun v ↦ ⟨G.dist s v % 2, Nat.mod_lt _ Nat.zero_lt_two⟩) fun {u v} huv ↦ by
    simpa [Fin.ext_iff] using (huv.dist_ne_iff_mod_two_ne (s := s)).mp (h u v huv)

/-- Value of `distParityColoring` at a vertex `v`. -/
theorem distParityColoring_apply (s : V) (h : ∀ u v, G.Adj u v → G.dist s u ≠ G.dist s v)
    (v : V) : G.distParityColoring s h v = ⟨G.dist s v % 2, Nat.mod_lt _ Nat.zero_lt_two⟩ := by
  rfl

/-- `distParityColoring` assigns colour `0` to the base vertex `s`. -/
@[simp]
theorem distParityColoring_self (s : V) (h : ∀ u v, G.Adj u v → G.dist s u ≠ G.dist s v) :
    G.distParityColoring s h s = 0 := by
  ext
  simp [distParityColoring_apply]

/-- `distParityColoring` assigns colour `0` precisely to vertices at even distance from `s`. -/
theorem distParityColoring_eq_zero_iff (s : V)
    (h : ∀ u v, G.Adj u v → G.dist s u ≠ G.dist s v) (v : V) :
    G.distParityColoring s h v = 0 ↔ Even (G.dist s v) := by
  simp [distParityColoring_apply, Fin.ext_iff, Nat.even_iff]

/-- `distParityColoring` assigns colour `1` precisely to vertices at odd distance from `s`. -/
theorem distParityColoring_eq_one_iff (s : V)
    (h : ∀ u v, G.Adj u v → G.dist s u ≠ G.dist s v) (v : V) :
    G.distParityColoring s h v = 1 ↔ Odd (G.dist s v) := by
  simp [distParityColoring_apply, Fin.ext_iff, Nat.odd_iff]

/-- If no edge joins vertices at the same distance from `s`, then the vertices at even and odd
distances from `s` form a bipartition of `G`. No connectivity assumption is needed. -/
theorem isBipartiteWith_even_odd_dist {s : V}
    (h : ∀ u v, G.Adj u v → G.dist s u ≠ G.dist s v) :
    G.IsBipartiteWith {v | Even (G.dist s v)} {v | Odd (G.dist s v)} where
  disjoint := Set.disjoint_left.mpr fun _ he ho ↦ (Nat.not_even_iff_odd.mpr ho) he
  mem_of_adj u v huv := by
    have hp := (huv.dist_ne_iff_even_iff_odd (s := s)).mp (h u v huv)
    rcases Nat.even_or_odd (G.dist s u) with he | ho
    · exact Or.inl ⟨he, hp.mp he⟩
    · refine Or.inr ⟨ho, ?_⟩
      rw [Set.mem_ofPred_eq, ← Nat.not_odd_iff_even, ← hp, Nat.not_even_iff_odd]
      exact ho

/-- If no edge joins two vertices at the same distance from `s`, then `G` is bipartite. No
connectivity assumption is needed. -/
theorem isBipartite_of_forall_adj_dist_ne {s : V}
    (h : ∀ u v, G.Adj u v → G.dist s u ≠ G.dist s v) : G.IsBipartite :=
  ⟨G.distParityColoring s h⟩

/-- In any `2`-colouring assigning colour `0` to `s`, every vertex reachable from `s` receives
colour `G.dist s v % 2`. -/
theorem Coloring.finTwo_apply_eq_dist_mod_two (c : G.Coloring (Fin 2)) {s v : V}
    (hsv : G.Reachable s v) (hs : c s = 0) :
    c v = ⟨G.dist s v % 2, Nat.mod_lt _ Nat.zero_lt_two⟩ := by
  let b : G.Coloring Bool := G.recolorOfEquiv finTwoEquiv c
  have hbf (x : V) : b x = false ↔ c x = 0 := by
    change finTwoEquiv (c x) = false ↔ c x = 0
    generalize c x = y
    fin_cases y <;> decide
  have hbs : b s = false := (hbf s).mpr hs
  have hcv : c v = 0 ↔ Even (G.dist s v) := by
    have hev := b.even_dist_iff hsv
    rw [hbs, Bool.false_eq_true, false_iff, Bool.not_eq_true] at hev
    exact (hbf v).symm.trans hev.symm
  ext
  rcases eq_or_ne (c v) 0 with h0 | h1
  · simp [h0, Nat.even_iff.mp (hcv.mp h0)]
  · have hlt := (c v).isLt
    have hval : (c v).val = 1 := by
      have : (c v).val ≠ 0 := fun hz ↦ h1 (Fin.ext hz)
      omega
    have hmod : G.dist s v % 2 = 1 := by
      have hne0 : G.dist s v % 2 ≠ 0 := fun hm ↦ h1 (hcv.mpr (Nat.even_iff.mpr hm))
      omega
    simp [hval, hmod]

/-- Walking from a vertex in the left side `A` of a bipartition `G.IsBipartiteWith A B`, the
endpoint lies in `A` if the walk has even length and in `B` if the walk has odd length. -/
private theorem IsBipartiteWith.mem_of_walk {A B : Set V} (h : G.IsBipartiteWith A B)
    {u v : V} (p : G.Walk u v) (hu : u ∈ A) :
    (Even p.length → v ∈ A) ∧ (Odd p.length → v ∈ B) := by
  induction p generalizing A B with
  | nil => exact ⟨fun _ ↦ hu, fun ho ↦ absurd ho (by simp)⟩
  | @cons a b c hab q ih =>
    have hb : b ∈ B := h.mem_of_mem_adj hu hab
    have ih' := ih h.symm hb
    refine ⟨fun he ↦ ?_, fun ho ↦ ?_⟩
    · rw [Walk.length_cons, Nat.even_add_one, Nat.not_even_iff_odd] at he
      exact ih'.right he
    · rw [Walk.length_cons, Nat.odd_add_one, Nat.not_odd_iff_even] at ho
      exact ih'.left ho

/-- On a preconnected graph, any bipartition `G.IsBipartiteWith A B` with `s ∈ A` necessarily has
`A = {v | Even (G.dist s v)}` and `B = {v | Odd (G.dist s v)}`. -/
theorem Preconnected.eq_even_odd_dist_of_isBipartiteWith (hG : G.Preconnected) {A B : Set V}
    (h : G.IsBipartiteWith A B) {s : V} (hs : s ∈ A) :
    A = {v | Even (G.dist s v)} ∧ B = {v | Odd (G.dist s v)} := by
  have hmem (v : V) : (Even (G.dist s v) → v ∈ A) ∧ (Odd (G.dist s v) → v ∈ B) := by
    obtain ⟨p, hp⟩ := (hG s v).exists_walk_length_eq_dist
    simpa [hp] using h.mem_of_walk p hs
  refine ⟨Set.ext fun v ↦ ⟨fun hv ↦ ?_, (hmem v).left⟩,
    Set.ext fun v ↦ ⟨fun hv ↦ ?_, (hmem v).right⟩⟩
  · by_contra he
    exact Set.disjoint_left.mp h.disjoint hv ((hmem v).right (Nat.not_even_iff_odd.mp he))
  · by_contra ho
    exact Set.disjoint_left.mp h.disjoint ((hmem v).left (Nat.not_odd_iff_even.mp ho)) hv

end ParityColoring

/-! ### Odd closed walks and simple odd cycles from same-layer edges -/

section OddCycles

/-- An edge `u - v` with `u` reachable from `s` and `G.dist s u = G.dist s v` yields a closed walk
at `s` of odd length `2 * G.dist s u + 1` traversing `s(u, v)`. -/
theorem exists_walk_odd_length_of_adj_dist_eq {s u v : V} (hsu : G.Reachable s u)
    (huv : G.Adj u v) (hdist : G.dist s u = G.dist s v) :
    ∃ p : G.Walk s s, p.length = 2 * G.dist s u + 1 ∧ s(u, v) ∈ p.edges := by
  obtain ⟨p, hp⟩ := hsu.exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := (hsu.trans huv.reachable).exists_walk_length_eq_dist
  refine ⟨(p.concat huv).append q.reverse, ?_, ?_⟩
  · simp only [Walk.length_append, Walk.length_concat, Walk.length_reverse, hp, hq, ← hdist]
    omega
  · simp [Walk.edges_append, Walk.edges_concat]

/-- On a shortest walk `p : G.Walk s u`, taking up to `w` has length `G.dist s w` and every proper
vertex of the suffix `p.dropUntil w hw` lies strictly farther from `s` than `w`. -/
private theorem shortest_dropUntil_dist_lt [DecidableEq V] {s u w : V} {p : G.Walk s u}
    (hp : p.IsPath) (hlen : p.length = G.dist s u) (hw : w ∈ p.support) :
    (p.takeUntil w hw).length = G.dist s w ∧
      (p.dropUntil w hw).length = G.dist s u - G.dist s w ∧
      ∀ z ∈ (p.dropUntil w hw).support.tail, G.dist s w < G.dist s z := by
  have htake : (p.takeUntil w hw).length = G.dist s w :=
    length_eq_dist_of_subwalk hlen (p.isSubwalk_takeUntil hw)
  have hsum : (p.takeUntil w hw).length + (p.dropUntil w hw).length = p.length := by
    simpa only [Walk.length_append] using congrArg Walk.length (p.take_spec hw)
  refine ⟨htake, by omega, fun z hz ↦ ?_⟩
  have hzp : z ∈ (p.dropUntil w hw).support := List.mem_of_mem_tail hz
  have hzw : z ≠ w := by
    have hnd := (hp.dropUntil hw).support_nodup
    rw [← Walk.cons_tail_support (p.dropUntil w hw), List.nodup_cons] at hnd
    rintro rfl
    exact hnd.left hz
  have hsub : ((p.takeUntil w hw).append ((p.dropUntil w hw).takeUntil z hzp)).IsSubwalk p := by
    refine ⟨.nil, (p.dropUntil w hw).dropUntil z hzp, ?_⟩
    rw [Walk.nil_append, ← Walk.append_assoc, Walk.take_spec, Walk.take_spec]
  have hzlen := length_eq_dist_of_subwalk hlen hsub
  have hpos : 0 < ((p.dropUntil w hw).takeUntil z hzp).length :=
    Walk.not_nil_iff_lt_length.mp fun hnil ↦ hzw hnil.eq.symm
  rw [Walk.length_append, htake] at hzlen
  omega

/-- A walk of length `0` has equal endpoints. -/
private theorem walk_eq_of_length_eq_zero {u v : V} (p : G.Walk u v) (h : p.length = 0) : u = v :=
  p.getVert_zero.symm.trans ((congrArg p.getVert h.symm).trans p.getVert_length)

/-- Auxiliary helper: for a deepest common vertex `w` of shortest paths `p : G.Walk s u` and
`q : G.Walk s v` with `G.Adj u v` and `G.dist s u = G.dist s v`, `v` does not lie on
`p.dropUntil w hwp`. -/
private theorem notMem_dropUntil_of_deepest [DecidableEq V] {s u v w : V}
    {p : G.Walk s u} {q : G.Walk s v} (hp : p.IsPath)
    (hlenp : p.length = G.dist s u) (huv : G.Adj u v) (hdist : G.dist s u = G.dist s v)
    (hwp : w ∈ p.support)
    (hmax : ∀ z ∈ p.support, z ∈ q.support → G.dist s z ≤ G.dist s w) :
    v ∉ (p.dropUntil w hwp).support := by
  obtain ⟨_, hp'len, hp'gt⟩ := shortest_dropUntil_dist_lt hp hlenp hwp
  intro hvp'
  rcases eq_or_ne v w with hvw | hvw
  · have hwu : w = u := walk_eq_of_length_eq_zero (p.dropUntil w hwp)
      (by rw [hp'len, hdist, ← hvw, Nat.sub_self])
    exact huv.ne (hwu.symm.trans hvw.symm)
  · have hvt : v ∈ (p.dropUntil w hwp).support.tail := by
      rw [← Walk.cons_tail_support (p.dropUntil w hwp), List.mem_cons] at hvp'
      exact hvp'.resolve_left hvw
    exact not_lt_of_ge (hmax v (p.support_dropUntil_subset_support hwp hvp') q.end_mem_support)
      (hp'gt v hvt)

/-- Auxiliary helper: for a deepest common vertex `w` of shortest paths `p : G.Walk s u` and
`q : G.Walk s v`, the tails of `(p.dropUntil w hwp).concat huv` and `(q.dropUntil w hwq).reverse`
are disjoint. -/
private theorem disjoint_tail_dropUntil_of_deepest [DecidableEq V] {s u v w : V}
    {p : G.Walk s u} {q : G.Walk s v} (hp : p.IsPath) (hq : q.IsPath)
    (hlenp : p.length = G.dist s u) (huv : G.Adj u v)
    (hwp : w ∈ p.support) (hwq : w ∈ q.support)
    (hmax : ∀ z ∈ p.support, z ∈ q.support → G.dist s z ≤ G.dist s w) :
    ((p.dropUntil w hwp).concat huv).support.tail.Disjoint
      (q.dropUntil w hwq).reverse.support.tail := by
  obtain ⟨_, _, hp'gt⟩ := shortest_dropUntil_dist_lt hp hlenp hwp
  intro z hzp hzq
  have hzq' : z ∈ (q.dropUntil w hwq).support := by
    simpa [Walk.support_reverse] using List.mem_of_mem_tail hzq
  have hzv : z ≠ v := by
    have hnd := (hq.dropUntil hwq).reverse.support_nodup
    rw [← Walk.cons_tail_support (q.dropUntil w hwq).reverse, List.nodup_cons] at hnd
    rintro rfl
    exact hnd.left hzq
  have hzp' : z ∈ (p.dropUntil w hwp).support.tail := by
    have hmem : z ∈ (p.dropUntil w hwp).support.tail ++ [v] := by
      simpa [Walk.support_concat,
        List.tail_append_of_ne_nil (p.dropUntil w hwp).support_ne_nil] using hzp
    simpa [hzv] using hmem
  exact not_lt_of_ge
    (hmax z (p.support_dropUntil_subset_support hwp (List.mem_of_mem_tail hzp'))
      (q.support_dropUntil_subset_support hwq hzq'))
    (hp'gt z hzp')

/-- Auxiliary helper building the simple odd cycle from the deepest common vertex `w` of two
shortest paths `p : G.Walk s u` and `q : G.Walk s v` joined by an edge `u - v` at equal distance
from `s`. -/
private theorem isCycle_of_deepest_common_vertex [DecidableEq V] {s u v w : V}
    {p : G.Walk s u} {q : G.Walk s v} (hp : p.IsPath) (hq : q.IsPath)
    (hlenp : p.length = G.dist s u) (hlenq : q.length = G.dist s v)
    (huv : G.Adj u v) (hdist : G.dist s u = G.dist s v)
    (hwp : w ∈ p.support) (hwq : w ∈ q.support)
    (hmax : ∀ z ∈ p.support, z ∈ q.support → G.dist s z ≤ G.dist s w) :
    let p' := p.dropUntil w hwp
    let q' := q.dropUntil w hwq
    ((p'.concat huv).append q'.reverse).IsCycle ∧
      ((p'.concat huv).append q'.reverse).length = 2 * (G.dist s u - G.dist s w) + 1 := by
  obtain ⟨_, hp'len, _⟩ := shortest_dropUntil_dist_lt hp hlenp hwp
  obtain ⟨_, hq'len, _⟩ := shortest_dropUntil_dist_lt hq hlenq hwq
  have hp'pos : 0 < (p.dropUntil w hwp).length := by
    by_contra h0
    have hwu : w = u := walk_eq_of_length_eq_zero (p.dropUntil w hwp) (by omega)
    have hwv : w = v := walk_eq_of_length_eq_zero (q.dropUntil w hwq) (by omega)
    exact huv.ne (hwu.symm.trans hwv)
  have hv_notMem := notMem_dropUntil_of_deepest hp hlenp huv hdist hwp hmax
  have hdisj := disjoint_tail_dropUntil_of_deepest hp hq hlenp huv hwp hwq hmax
  refine ⟨((hp.dropUntil hwp).concat hv_notMem huv).isCycle_append (hq.dropUntil hwq).reverse hdisj
    (Or.inl (by simp only [Walk.length_concat]; omega)), ?_⟩
  simp only [Walk.length_append, Walk.length_concat, Walk.length_reverse, hp'len, hq'len, ← hdist]
  omega

/-- **BFS odd-cycle extraction.** An edge `u - v` with `u` reachable from `s` and
`G.dist s u = G.dist s v` lies on a simple cycle of odd length at most `2 * G.dist s u + 1`. -/
theorem exists_isCycle_odd_length_le_of_adj_dist_eq {s u v : V} (hsu : G.Reachable s u)
    (huv : G.Adj u v) (hdist : G.dist s u = G.dist s v) :
    ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ Odd c.length ∧
      c.length ≤ 2 * G.dist s u + 1 ∧ s(u, v) ∈ c.edges := by
  classical
  obtain ⟨p, hp, hlenp⟩ := hsu.exists_path_of_dist
  obtain ⟨q, hq, hlenq⟩ := (hsu.trans huv.reachable).exists_path_of_dist
  let common : Finset V := (p.support.filter (· ∈ q.support)).toFinset
  have hne : common.Nonempty := ⟨s, by simp [common]⟩
  obtain ⟨w, hw, hmax⟩ := common.exists_max_image (G.dist s) hne
  have hwp : w ∈ p.support := (List.mem_filter.mp (List.mem_toFinset.mp hw)).left
  have hwq : w ∈ q.support := by
    simpa using (List.mem_filter.mp (List.mem_toFinset.mp hw)).right
  have hmax' : ∀ z ∈ p.support, z ∈ q.support → G.dist s z ≤ G.dist s w := fun z hzp hzq ↦
    hmax z (by simp [common, hzp, hzq])
  obtain ⟨hcyc, hlen⟩ :=
    isCycle_of_deepest_common_vertex hp hq hlenp hlenq huv hdist hwp hwq hmax'
  refine ⟨w, ((p.dropUntil w hwp).concat huv).append (q.dropUntil w hwq).reverse, hcyc,
    ⟨G.dist s u - G.dist s w, hlen⟩, by omega, ?_⟩
  simp [Walk.edges_append, Walk.edges_concat]

/-- If every step of a walk `p` starting at `s` changes the distance from `s`, then the distance
modulo `2` of the `k`-th vertex equals `k % 2`. -/
private theorem getVert_dist_mod_two_eq {s v : V} (p : G.Walk s v) {k : ℕ} (hk : k ≤ p.length)
    (h : ∀ i < k, G.dist s (p.getVert i) ≠ G.dist s (p.getVert (i + 1))) :
    G.dist s (p.getVert k) % 2 = k % 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (Nat.le_of_succ_le hk) fun i hi ↦ h i (Nat.lt_succ_of_lt hi)
    have hadj : G.Adj (p.getVert k) (p.getVert (k + 1)) := p.adj_getVert_succ hk
    have hmod := (hadj.dist_ne_iff_mod_two_ne (s := s)).mp (h k (Nat.lt_succ_self k))
    omega

/-- Every odd closed walk `p` at `s` traverses an intra-layer edge `u - v` with `u` reachable from
`s`, `G.dist s u = G.dist s v`, and `2 * G.dist s u + 1 ≤ p.length`. -/
theorem exists_adj_dist_eq_of_odd_walk {s : V} {p : G.Walk s s} (hp : Odd p.length) :
    ∃ u v, G.Reachable s u ∧ G.Adj u v ∧ G.dist s u = G.dist s v ∧
      2 * G.dist s u + 1 ≤ p.length ∧ s(u, v) ∈ p.edges := by
  have hex : ∃ i < p.length, G.dist s (p.getVert i) = G.dist s (p.getVert (i + 1)) := by
    by_contra hno
    push Not at hno
    have hmod := getVert_dist_mod_two_eq p le_rfl hno
    rw [Walk.getVert_length, dist_self, Nat.zero_mod, Nat.odd_iff.mp hp] at hmod
    exact Nat.zero_ne_one hmod
  obtain ⟨i, hi, heq⟩ := hex
  have hadj : G.Adj (p.getVert i) (p.getVert (i + 1)) := p.adj_getVert_succ hi
  have hle1 : G.dist s (p.getVert i) ≤ i :=
    (G.dist_le (p.take i)).trans (by simp [Walk.take_length])
  have hle2 : G.dist s (p.getVert (i + 1)) ≤ p.length - (i + 1) := by
    have hrev := G.dist_le (p.drop (i + 1)).reverse
    simpa [Walk.length_reverse, Walk.drop_length] using hrev
  have hedge : s(p.getVert i, p.getVert (i + 1)) ∈ p.edges := by
    have hlen : i < p.edges.length := by simpa using hi
    rw [← Walk.getElem_edges hlen]
    exact List.getElem_mem hlen
  exact ⟨p.getVert i, p.getVert (i + 1), (p.take i).reachable, hadj, heq, by omega, hedge⟩

/-- **Bounded-radius BFS odd-walk criterion.** There is a closed walk at `s` of odd length at most
`2k + 1` if and only if some intra-layer edge reachable from `s` lies at distance at most `k`
from `s`. -/
theorem exists_walk_odd_length_le_iff_exists_adj_dist_eq_le (s : V) (k : ℕ) :
    (∃ p : G.Walk s s, Odd p.length ∧ p.length ≤ 2 * k + 1) ↔
      ∃ u v, G.Reachable s u ∧ G.Adj u v ∧ G.dist s u = G.dist s v ∧ G.dist s u ≤ k := by
  constructor
  · rintro ⟨p, ho, hlen⟩
    obtain ⟨u, v, hsu, huv, hdist, hbound, -⟩ := exists_adj_dist_eq_of_odd_walk ho
    exact ⟨u, v, hsu, huv, hdist, by omega⟩
  · rintro ⟨u, v, hsu, huv, hdist, hk⟩
    obtain ⟨p, hlen, -⟩ := exists_walk_odd_length_of_adj_dist_eq hsu huv hdist
    exact ⟨p, ⟨G.dist s u, hlen⟩, by omega⟩

/-- There is a closed walk of odd length at `s` if and only if some edge in the connected
component of `s` joins two vertices at equal distance from `s`. -/
theorem exists_walk_odd_length_iff_exists_adj_dist_eq (s : V) :
    (∃ p : G.Walk s s, Odd p.length) ↔
      ∃ u v, G.Reachable s u ∧ G.Adj u v ∧ G.dist s u = G.dist s v := by
  constructor
  · rintro ⟨p, ho⟩
    obtain ⟨u, v, hsu, huv, hdist, -, -⟩ := exists_adj_dist_eq_of_odd_walk ho
    exact ⟨u, v, hsu, huv, hdist⟩
  · rintro ⟨u, v, hsu, huv, hdist⟩
    obtain ⟨p, hlen, -⟩ := exists_walk_odd_length_of_adj_dist_eq hsu huv hdist
    exact ⟨p, G.dist s u, hlen⟩

/-- If an edge `u - v` with `u` reachable from `s` joins two vertices at equal distance from `s`,
then `G` is not bipartite. -/
theorem not_isBipartite_of_adj_dist_eq {s u v : V} (hsu : G.Reachable s u)
    (huv : G.Adj u v) (hdist : G.dist s u = G.dist s v) : ¬G.IsBipartite :=
  fun hb ↦ hb.dist_ne_of_adj huv hsu hdist

end OddCycles

/-! ### Bipartiteness characterisations via BFS distance layers -/

section Characterisation

/-- Distances inside a connected component `C.toSimpleGraph` agree with distances in `G`. -/
theorem ConnectedComponent.edist_toSimpleGraph (C : G.ConnectedComponent) (u v : C) :
    C.toSimpleGraph.edist u v = G.edist u.val v.val := by
  classical
  refine le_antisymm ?_ (C.toSimpleGraph_hom.edist_le u v)
  obtain ⟨p, hp⟩ := (C.reachable_of_mem_supp u.prop v.prop).exists_walk_length_eq_edist
  have hsub : ∀ w ∈ p.support, w ∈ C.supp := fun w hw ↦ by
    have hreach : G.Reachable u.val w := Walk.reachable (p.takeUntil w hw)
    rw [ConnectedComponent.mem_supp_iff]
    exact (ConnectedComponent.sound hreach).symm.trans (C.mem_supp_iff u.val |>.mp u.prop)
  exact (C.toSimpleGraph.edist_le (p.induce C.supp hsub)).trans_eq
    ((congrArg Nat.cast (Walk.length_induce hsub)).trans hp)

/-- Graph distance inside a connected component `C.toSimpleGraph` agrees with distance in `G`. -/
theorem ConnectedComponent.dist_toSimpleGraph (C : G.ConnectedComponent) (u v : C) :
    C.toSimpleGraph.dist u v = G.dist u.val v.val :=
  congrArg ENat.toNat (C.edist_toSimpleGraph u v)

/-- For an arbitrary (not necessarily connected) graph `G` and vertex `s`, no edge joins two
vertices at the same distance from `s` if and only if `G` is bipartite and every edge lies in the
connected component of `s`. -/
theorem forall_adj_dist_ne_iff (s : V) :
    (∀ u v, G.Adj u v → G.dist s u ≠ G.dist s v) ↔
      G.IsBipartite ∧ ∀ u v, G.Adj u v → G.Reachable s u :=
  ⟨fun h ↦ ⟨isBipartite_of_forall_adj_dist_ne h,
      fun u v huv ↦ huv.reachable_of_dist_ne (h u v huv)⟩,
    fun ⟨hb, hr⟩ u v huv ↦ hb.dist_ne_of_adj huv (hr u v huv)⟩

/-- **Componentwise BFS bipartiteness criterion.** The connected component of `s` is bipartite if
and only if no edge reachable from `s` joins two vertices at equal distance from `s`. -/
theorem isBipartite_toSimpleGraph_connectedComponentMk_iff (s : V) :
    (G.connectedComponentMk s).toSimpleGraph.IsBipartite ↔
      ∀ u v, G.Reachable s u → G.Adj u v → G.dist s u ≠ G.dist s v := by
  set C := G.connectedComponentMk s
  have hs : s ∈ C.supp := (C.mem_supp_iff s).mpr rfl
  constructor
  · intro hb u v hsu huv
    have hu : u ∈ C.supp := (C.mem_supp_iff u).mpr (ConnectedComponent.sound hsu).symm
    have hv : v ∈ C.supp := C.mem_supp_of_adj_mem_supp hu huv
    have hne := hb.dist_ne_of_adj (x := ⟨s, hs⟩) (v := ⟨u, hu⟩) (w := ⟨v, hv⟩)
      ((C.toSimpleGraph_adj hu hv).mpr huv) (C.reachable_toSimpleGraph hs hu)
    rwa [C.dist_toSimpleGraph, C.dist_toSimpleGraph] at hne
  · intro h
    refine isBipartite_of_forall_adj_dist_ne (s := ⟨s, hs⟩) fun u v huv ↦ ?_
    have hsu : G.Reachable s u.val := C.reachable_of_mem_supp hs u.prop
    rw [C.dist_toSimpleGraph, C.dist_toSimpleGraph]
    exact h u.val v.val hsu ((C.toSimpleGraph_adj u.prop v.prop).mp huv)

/-- The connected component of `s` is bipartite if and only if every finite extended-distance layer
`{v | G.edist s v = (k : ℕ∞)}` is an independent set. -/
theorem isBipartite_toSimpleGraph_connectedComponentMk_iff_forall_isIndepSet_edist_eq (s : V) :
    (G.connectedComponentMk s).toSimpleGraph.IsBipartite ↔
      ∀ k : ℕ, G.IsIndepSet {v | G.edist s v = (k : ℕ∞)} := by
  rw [isBipartite_toSimpleGraph_connectedComponentMk_iff,
    forall_isIndepSet_edist_eq_iff_forall_reachable_adj_dist_ne]

/-- **Global BFS bipartiteness criterion.** An arbitrary graph `G` (possibly disconnected or empty)
is bipartite if and only if for every base vertex `s`, no edge in the component of `s` joins two
vertices at the same distance from `s`. -/
theorem isBipartite_iff_forall_reachable_adj_dist_ne :
    G.IsBipartite ↔ ∀ s u v, G.Reachable s u → G.Adj u v → G.dist s u ≠ G.dist s v := by
  rw [IsBipartite, colorable_iff_forall_connectedComponent]
  constructor
  · intro hc s
    exact (isBipartite_toSimpleGraph_connectedComponentMk_iff s).mp (hc (G.connectedComponentMk s))
  · intro h c
    obtain ⟨s, rfl⟩ := c.exists_rep
    exact (isBipartite_toSimpleGraph_connectedComponentMk_iff s).mpr (h s)

/-- An arbitrary graph `G` is bipartite if and only if for every vertex `s` and every `k : ℕ`, the
finite extended-distance layer `{v | G.edist s v = (k : ℕ∞)}` is an independent set. -/
theorem isBipartite_iff_forall_isIndepSet_edist_eq :
    G.IsBipartite ↔ ∀ (s : V) (k : ℕ), G.IsIndepSet {v | G.edist s v = (k : ℕ∞)} := by
  simp_rw [forall_isIndepSet_edist_eq_iff_forall_reachable_adj_dist_ne]
  exact isBipartite_iff_forall_reachable_adj_dist_ne

/-- A preconnected graph `G` with a vertex `s` is bipartite if and only if no edge joins two
vertices at the same distance from `s`. -/
theorem Preconnected.isBipartite_iff_forall_adj_dist_ne (hG : G.Preconnected) (s : V) :
    G.IsBipartite ↔ ∀ u v, G.Adj u v → G.dist s u ≠ G.dist s v := by
  rw [forall_adj_dist_ne_iff]
  exact (and_iff_left fun u _ _ ↦ hG s u).symm

/-- **Bipartiteness by breadth-first distance layers.** A connected graph `G` is bipartite if and
only if no edge joins two vertices at the same distance from a fixed vertex `s`. -/
theorem isBipartite_iff_forall_adj_dist_ne (hG : G.Connected) (s : V) :
    G.IsBipartite ↔ ∀ u v, G.Adj u v → G.dist s u ≠ G.dist s v :=
  hG.preconnected.isBipartite_iff_forall_adj_dist_ne s

/-- A preconnected graph is bipartite if and only if every distance layer `{v | G.dist s v = k}`
from `s` is an independent set. -/
theorem Preconnected.isBipartite_iff_forall_isIndepSet_dist_eq (hG : G.Preconnected) (s : V) :
    G.IsBipartite ↔ ∀ k : ℕ, G.IsIndepSet {v | G.dist s v = k} := by
  rw [hG.isBipartite_iff_forall_adj_dist_ne s, forall_isIndepSet_dist_eq_iff_forall_adj_dist_ne]

/-- A preconnected graph is bipartite if and only if every edge joins vertices in consecutive
distance layers from `s`. -/
theorem Preconnected.isBipartite_iff_forall_adj_dist_eq_add_one (hG : G.Preconnected) (s : V) :
    G.IsBipartite ↔
      ∀ u v, G.Adj u v → G.dist s v = G.dist s u + 1 ∨ G.dist s u = G.dist s v + 1 := by
  rw [hG.isBipartite_iff_forall_adj_dist_ne s]
  exact forall₂_congr fun _ _ ↦ imp_congr_right fun huv ↦ huv.dist_ne_iff_dist_eq_add_one_or

/-- A preconnected graph is bipartite if and only if every edge reverses the parity of the distance
from `s`. -/
theorem Preconnected.isBipartite_iff_forall_adj_even_dist_iff_odd (hG : G.Preconnected) (s : V) :
    G.IsBipartite ↔ ∀ u v, G.Adj u v → (Even (G.dist s u) ↔ Odd (G.dist s v)) := by
  rw [hG.isBipartite_iff_forall_adj_dist_ne s]
  exact forall₂_congr fun _ _ ↦ imp_congr_right fun huv ↦ huv.dist_ne_iff_even_iff_odd

/-- A preconnected graph is bipartite if and only if the vertices at even and odd distances from
`s` form a bipartition of `G`. -/
theorem Preconnected.isBipartite_iff_isBipartiteWith_even_odd_dist (hG : G.Preconnected) (s : V) :
    G.IsBipartite ↔ G.IsBipartiteWith {v | Even (G.dist s v)} {v | Odd (G.dist s v)} :=
  ⟨fun hb ↦ isBipartiteWith_even_odd_dist ((hG.isBipartite_iff_forall_adj_dist_ne s).mp hb),
    IsBipartiteWith.isBipartite⟩

/-- On a finite preconnected graph, `G` is bipartite if and only if every vertex has no neighbour in
the same distance layer from `s`. -/
theorem Preconnected.isBipartite_iff_forall_card_adj_dist_eq_zero [Fintype V] [DecidableRel G.Adj]
    (hG : G.Preconnected) (s : V) :
    G.IsBipartite ↔ ∀ y : V, #{z | G.Adj y z ∧ G.dist s z = G.dist s y} = 0 := by
  rw [hG.isBipartite_iff_forall_adj_dist_ne s]
  simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ, true_imp_iff,
    not_and]
  exact forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦ ne_comm

/-- On a finite preconnected graph, `G` is bipartite if and only if every vertex's degree equals
the sum of its neighbours one step closer to `s` and one step farther from `s`. -/
theorem Preconnected.isBipartite_iff_forall_card_adj_dist_add_card_eq_degree [Fintype V]
    [DecidableRel G.Adj] (hG : G.Preconnected) (s : V) :
    G.IsBipartite ↔
      ∀ y : V, #{z | G.Adj y z ∧ G.dist s z + 1 = G.dist s y} +
        #{z | G.Adj y z ∧ G.dist s z = G.dist s y + 1} = G.degree y := by
  rw [hG.isBipartite_iff_forall_card_adj_dist_eq_zero s]
  refine forall_congr' fun y ↦ ?_
  have hsum := G.card_adj_dist_add_card_add_card_eq_degree s y
  omega

end Characterisation

/-! ### The distance-preserving bipartite layered subgraph -/

section LayeredSubgraph

/-- Restricting `G` to edges between vertices of even and odd distance from `s` keeps precisely the
edges whose endpoints lie at distinct distances from `s`. -/
theorem between_even_odd_dist_adj (s u v : V) :
    (G.between {w | Even (G.dist s w)} {w | Odd (G.dist s w)}).Adj u v ↔
      G.Adj u v ∧ G.dist s u ≠ G.dist s v := by
  rw [between_adj]
  refine and_congr_right fun huv ↦ ?_
  rw [huv.dist_ne_iff_even_iff_odd]
  constructor
  · rintro (⟨he, ho⟩ | ⟨ho, he⟩)
    · exact ⟨fun _ ↦ ho, fun _ ↦ he⟩
    · exact ⟨fun h ↦ absurd h (Nat.not_even_iff_odd.mpr ho),
        fun h ↦ absurd h (Nat.not_odd_iff_even.mpr he)⟩
  · intro h
    rcases Nat.even_or_odd (G.dist s u) with he | ho
    · exact Or.inl ⟨he, h.mp he⟩
    · exact Or.inr ⟨ho, Nat.not_odd_iff_even.mp fun ho' ↦
        (Nat.not_even_iff_odd.mpr ho) (h.mpr ho')⟩

/-- The layered subgraph `G.between {w | Even (G.dist s w)} {w | Odd (G.dist s w)}` is bipartite
with parts `{w | Even (G.dist s w)}` and `{w | Odd (G.dist s w)}`. -/
theorem between_even_odd_dist_isBipartiteWith (s : V) :
    (G.between {w | Even (G.dist s w)} {w | Odd (G.dist s w)}).IsBipartiteWith
      {w | Even (G.dist s w)} {w | Odd (G.dist s w)} :=
  between_isBipartiteWith (Set.disjoint_left.mpr fun _ he ho ↦ (Nat.not_even_iff_odd.mpr ho) he)

/-- Deleting all intra-layer edges from `s` always yields a bipartite subgraph of `G`. -/
theorem between_even_odd_dist_isBipartite (s : V) :
    (G.between {w | Even (G.dist s w)} {w | Odd (G.dist s w)}).IsBipartite :=
  (between_even_odd_dist_isBipartiteWith s).isBipartite

/-- Every shortest walk starting at `s` uses only edges between consecutive layers and hence lifts
into `G.between {w | Even (G.dist s w)} {w | Odd (G.dist s w)}`. -/
private theorem exists_walk_between_even_odd_dist_of_length_eq_dist {s v : V} {p : G.Walk s v}
    (hp : p.length = G.dist s v) :
    ∃ q : (G.between {w | Even (G.dist s w)} {w | Odd (G.dist s w)}).Walk s v,
      q.length = p.length := by
  let H := G.between {w | Even (G.dist s w)} {w | Odd (G.dist s w)}
  have hmem : ∀ e ∈ p.edges, e ∈ H.edgeSet := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    have hlt : i < p.length := by simpa using hi
    rw [Walk.getElem_edges hi, mem_edgeSet, between_even_odd_dist_adj]
    have h1 : G.dist s (p.getVert i) = i := by
      have hsub := length_eq_dist_of_subwalk hp (p.isSubwalk_take i)
      simpa [Walk.take_length, Nat.min_eq_left (Nat.le_of_lt hlt)] using hsub.symm
    have h2 : G.dist s (p.getVert (i + 1)) = i + 1 := by
      have hsub := length_eq_dist_of_subwalk hp (p.isSubwalk_take (i + 1))
      simpa [Walk.take_length, Nat.min_eq_left (Nat.succ_le_of_lt hlt)] using hsub.symm
    exact ⟨p.adj_getVert_succ hlt, by omega⟩
  exact ⟨p.transfer H hmem, Walk.length_transfer p hmem⟩

/-- Deleting all intra-layer edges from `s` preserves reachability from `s`. -/
theorem reachable_between_even_odd_dist_iff (s v : V) :
    (G.between {w | Even (G.dist s w)} {w | Odd (G.dist s w)}).Reachable s v ↔
      G.Reachable s v := by
  constructor
  · exact fun ⟨q⟩ ↦ ⟨q.map (Hom.ofLE between_le)⟩
  · intro h
    obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
    obtain ⟨q, -⟩ := exists_walk_between_even_odd_dist_of_length_eq_dist hp
    exact ⟨q⟩

/-- Deleting all intra-layer edges from `s` preserves every extended distance from `s`. -/
theorem edist_between_even_odd_dist (s v : V) :
    (G.between {w | Even (G.dist s w)} {w | Odd (G.dist s w)}).edist s v = G.edist s v := by
  refine le_antisymm ?_ (edist_anti between_le)
  by_cases hr : G.Reachable s v
  · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    obtain ⟨q, hq⟩ := exists_walk_between_even_odd_dist_of_length_eq_dist hp
    exact (edist_le q).trans_eq (by rw [hq, hp, hr.coe_dist_eq_edist])
  · rw [edist_eq_top_of_not_reachable hr]
    exact le_top

/-- Deleting all intra-layer edges from `s` preserves every distance from `s`. -/
theorem dist_between_even_odd_dist (s v : V) :
    (G.between {w | Even (G.dist s w)} {w | Odd (G.dist s w)}).dist s v = G.dist s v :=
  congrArg ENat.toNat (edist_between_even_odd_dist s v)

/-- Deleting all intra-layer edges from `s` preserves preconnectedness. -/
theorem Preconnected.between_even_odd_dist (hG : G.Preconnected) (s : V) :
    (G.between {w | Even (G.dist s w)} {w | Odd (G.dist s w)}).Preconnected := fun u v ↦
  ((reachable_between_even_odd_dist_iff s u).mpr (hG s u)).symm.trans
    ((reachable_between_even_odd_dist_iff s v).mpr (hG s v))

/-- Deleting all intra-layer edges from `s` in a connected graph produces a connected bipartite
spanning subgraph with the exact same distances from `s`. -/
theorem Connected.between_even_odd_dist (hG : G.Connected) (s : V) :
    (G.between {w | Even (G.dist s w)} {w | Odd (G.dist s w)}).Connected where
  preconnected := hG.preconnected.between_even_odd_dist s
  nonempty := ⟨s⟩

/-- On a preconnected graph, deleting all intra-layer edges from `s` leaves `G` unchanged if and
only if `G` is bipartite. -/
theorem Preconnected.between_even_odd_dist_eq_self_iff (hG : G.Preconnected) (s : V) :
    G.between {w | Even (G.dist s w)} {w | Odd (G.dist s w)} = G ↔ G.IsBipartite := by
  rw [hG.isBipartite_iff_forall_adj_dist_ne s, SimpleGraph.ext_iff]
  simp only [funext_iff, eq_iff_iff, between_even_odd_dist_adj, and_iff_left_iff_imp]

end LayeredSubgraph

/-! ### Concrete checks and sharpness examples -/

section Examples

/-- The 4-cycle from `0` has distances `0, 1, 2, 1`, no intra-layer edge, and is bipartite. -/
example :
    (∀ u v, (cycleGraph 4).Adj u v → (cycleGraph 4).dist 0 u ≠ (cycleGraph 4).dist 0 v) ∧
      (cycleGraph 4).IsBipartite := by
  have hno : ∀ u v, (cycleGraph 4).Adj u v → (cycleGraph 4).dist 0 u ≠ (cycleGraph 4).dist 0 v := by
    intro u v huv
    rw [cycleGraph_dist, cycleGraph_dist]
    rw [TauCeti.cycleGraph_adj_iff_val (by decide)] at huv
    fin_cases u <;> fin_cases v <;> simp_all [Nat.dist]
  exact ⟨hno, (isBipartite_iff_forall_adj_dist_ne connected_cycleGraph 0).mpr hno⟩

/-- The triangle `cycleGraph 3` from `0` has distances `0, 1, 1`, so edge `1 - 2` lies in layer `1`
and `cycleGraph 3` is not bipartite. -/
example :
    (cycleGraph 3).Adj 1 2 ∧ (cycleGraph 3).dist 0 1 = 1 ∧ (cycleGraph 3).dist 0 2 = 1 ∧
      ¬(cycleGraph 3).IsBipartite := by
  have hadj : (cycleGraph 3).Adj 1 2 := by
    rw [TauCeti.cycleGraph_adj_iff_val (by decide)]
    decide
  have h1 : (cycleGraph 3).dist 0 1 = 1 := by simp [cycleGraph_dist, Nat.dist]
  have h2 : (cycleGraph 3).dist 0 2 = 1 := by simp [cycleGraph_dist, Nat.dist]
  exact ⟨hadj, h1, h2, not_isBipartite_of_adj_dist_eq (connected_cycleGraph 0 1) hadj
    (h1.trans h2.symm)⟩

/-- In the 5-cycle from `0`, distances are `0, 1, 2, 2, 1`, so edge `2 - 3` lies in layer `2` and
`cycleGraph 5` is not bipartite; deleting `s(2, 3)` is precisely the layered bipartite subgraph
`between {even dist} {odd dist}`, which keeps all distances from `0` and has colour classes
`{0, 2, 3}` and `{1, 4}`. -/
example :
    ¬(cycleGraph 5).IsBipartite ∧
      (cycleGraph 5).between {v | Even ((cycleGraph 5).dist 0 v)}
        {v | Odd ((cycleGraph 5).dist 0 v)} = (cycleGraph 5).deleteEdges {s(2, 3)} ∧
      {v : Fin 5 | Even ((cycleGraph 5).dist 0 v)} = ({0, 2, 3} : Set (Fin 5)) ∧
      {v : Fin 5 | Odd ((cycleGraph 5).dist 0 v)} = ({1, 4} : Set (Fin 5)) := by
  have hadj : (cycleGraph 5).Adj 2 3 := by
    rw [TauCeti.cycleGraph_adj_iff_val (by decide)]
    decide
  have hdist2 : (cycleGraph 5).dist 0 2 = 2 := by simp [cycleGraph_dist, Nat.dist]
  have hdist3 : (cycleGraph 5).dist 0 3 = 2 := by simp [cycleGraph_dist, Nat.dist]
  refine ⟨not_isBipartite_of_adj_dist_eq (connected_cycleGraph 0 2) hadj (hdist2.trans hdist3.symm),
    ?_, ?_, ?_⟩
  · ext u v
    rw [between_even_odd_dist_adj, deleteEdges_adj, cycleGraph_dist, cycleGraph_dist,
      TauCeti.cycleGraph_adj_iff_val (by decide), Set.mem_singleton_iff, Sym2.eq_iff]
    fin_cases u <;> fin_cases v <;> decide
  · ext v
    simp only [Set.mem_ofPred_eq, cycleGraph_dist, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases v <;> decide
  · ext v
    simp only [Set.mem_ofPred_eq, cycleGraph_dist, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases v <;> decide

/-- **Sharpness of connectivity (`G.Connected` / `G.Reachable s u`)**: on `Fin 3`, the single edge
`1 - 2` together with isolated vertex `0` is bipartite, yet `G.dist 0 1 = 0 = G.dist 0 2`. -/
example :
    let G : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s(1, 2)}
    G.IsBipartite ∧ G.Adj 1 2 ∧ G.dist 0 1 = G.dist 0 2 := by
  let G : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s(1, 2)}
  have hadj : G.Adj 1 2 := by simp [G, SimpleGraph.fromEdgeSet_adj]
  have hnr1 : ¬G.Reachable 0 1 := by
    rintro ⟨p⟩
    cases p with
    | cons h _ =>
      simp only [G, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at h
      omega
  have hnr2 : ¬G.Reachable 0 2 := fun h ↦ hnr1 (h.trans hadj.symm.reachable)
  have hb : G.IsBipartite := by
    refine ⟨Coloring.mk (fun v : Fin 3 ↦ if v = 1 then 1 else 0) fun {u v} huv ↦ ?_⟩
    simp only [G, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at huv
    fin_cases u <;> fin_cases v <;> simp_all
  exact ⟨hb, hadj, by rw [dist_eq_zero_of_not_reachable hnr1, dist_eq_zero_of_not_reachable hnr2]⟩

/-- **Sharpness of `Preconnected` in `Preconnected.eq_even_odd_dist_of_isBipartiteWith`**: on
`(⊥ : SimpleGraph Bool)`, `{false}` and `∅` form a bipartition containing `false`, yet
`{v | Even ((⊥ : SimpleGraph Bool).dist false v)} = Set.univ ≠ {false}`. -/
example :
    (⊥ : SimpleGraph Bool).IsBipartiteWith {false} ∅ ∧
      false ∈ ({false} : Set Bool) ∧
      ({false} : Set Bool) ≠ {v | Even ((⊥ : SimpleGraph Bool).dist false v)} := by
  refine ⟨⟨Set.disjoint_empty _, fun _ _ h ↦ False.elim h⟩, rfl, fun h ↦ ?_⟩
  have hmem : true ∈ ({false} : Set Bool) := by
    rw [h]
    simp
  exact Bool.noConfusion hmem

/-- **Sharpness of `s ∈ A` in `Preconnected.eq_even_odd_dist_of_isBipartiteWith`**: on the
connected graph `⊤ : SimpleGraph Bool`, `{true}` and `{false}` form a bipartition with
`false ∉ {true}`, and `{true} ≠ {v | Even ((⊤ : SimpleGraph Bool).dist false v)}`. -/
example :
    (⊤ : SimpleGraph Bool).Preconnected ∧
      (⊤ : SimpleGraph Bool).IsBipartiteWith {true} {false} ∧
      ({true} : Set Bool) ≠ {v | Even ((⊤ : SimpleGraph Bool).dist false v)} := by
  refine ⟨connected_top.preconnected,
    ⟨by simp, fun u v huv ↦ by cases u <;> cases v <;> simp_all⟩, fun h ↦ ?_⟩
  have hmem : false ∈ ({true} : Set Bool) := by
    rw [h]
    simp
  exact Bool.noConfusion hmem

end Examples

end SimpleGraph
