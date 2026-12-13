/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Pretransitive
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Vertex degrees and graph actions

A vertex of degree at least `k` has `k` distinct neighbours, and a vertex of degree greater than
`k` keeps `k` distinct neighbours after any single vertex is set aside. For `k = 2` this is the
step that grows a branch vertex into a star: the vertex set aside is the neighbour already used,
for instance the next vertex along a path, and the two remaining neighbours are new leaves.

A group action preserving adjacency preserves the degree of every vertex with a finite neighbour
set, without requiring a finite vertex set; a pretransitive one makes all such degrees equal.

A vertex outside a finite set `s` has, among the vertices of `s`, as many neighbours in `G` and in
`Gᶜ` together as `s` has vertices: the degree count behind `SimpleGraph.degree_compl`, relative to
`s`.

## Main results

* `SimpleGraph.degree_smul`: a graph action preserves degrees.
* `SimpleGraph.degree_eq_of_pretransitive`: a pretransitive graph action makes degrees equal.
* `SimpleGraph.neighborSet_nontrivial_iff_one_lt_degree`: a vertex has at least two neighbours
  exactly when its degree exceeds `1`.
* `SimpleGraph.exists_injective_adj_ne_of_lt_degree`: a vertex of degree greater than `k` has an
  injective `Fin k`-indexed family of neighbours, all different from any given vertex.
* `SimpleGraph.exists_adj_adj_ne_of_three_le_degree`: the case `k = 2`, as two distinct
  neighbours.
* `SimpleGraph.exists_injective_adj_of_le_degree`: a vertex of degree at least `k` has an
  injective `Fin k`-indexed family of neighbours.
* `SimpleGraph.card_filter_adj_add_card_filter_compl_adj`: the neighbours in `s` of a vertex
  outside `s`, in `G` and in `Gᶜ`, number `#s` together.
* `SimpleGraph.IsRegularOfDegree.two_mul_card_edgeFinset`: a `d`-regular graph on `n` vertices has
  `2 e = n d` edges, so for `d ≥ 2` it has at least as many edges as vertices
  (`SimpleGraph.IsRegularOfDegree.card_le_card_edgeFinset`).
* `SimpleGraph.card_mul_minDegree_lt_two_mul_card_edgeFinset`: a graph on `n` vertices with `e`
  edges that is not regular has `n δ < 2 e`, so its minimum degree is below its average degree.
* `SimpleGraph.card_edgeFinset_le_of_degree_le`: a graph whose degrees are bounded, under a
  bijection of the vertices, by those of another graph has at most as many edges, and
  `SimpleGraph.degree_eq_of_degree_le_of_card_edgeFinset_le`: if it has at least as many edges,
  the degrees agree.
-/

public section

namespace SimpleGraph

/-- The degree of a vertex in the subgraph induced on its connected component is its degree in the
graph. -/
theorem ConnectedComponent.degree_induce_supp {V : Type*} {G : SimpleGraph V}
    (c : G.ConnectedComponent)
    (v : c.supp) [Fintype (G.neighborSet v)] [Fintype ((G.induce c.supp).neighborSet v)] :
    (G.induce c.supp).degree v = G.degree v := by
  let : Fintype (G.neighborSet (Embedding.induce (G := G) c.supp v)) :=
    inferInstanceAs (Fintype (G.neighborSet v))
  symm
  refine Embedding.degree_eq_of_neighborSet_subset_range
    (f := Embedding.induce (G := G) c.supp) (v := v) ?_
  intro w hw
  exact ⟨⟨w, (c.mem_supp_congr_adj hw).mp v.property⟩, rfl⟩

/-- **`k` distinct neighbours of `v` other than a given vertex `x`, indexed by `Fin k`, from a
degree greater than `k`.** -/
theorem exists_injective_adj_ne_of_lt_degree {V : Type*} {G : SimpleGraph V} {v : V}
    [Fintype (G.neighborSet v)] {k : ℕ} (hv : k < G.degree v) (x : V) :
    ∃ c : Fin k → V, Function.Injective c ∧ (∀ i, G.Adj v (c i)) ∧ ∀ i, c i ≠ x := by
  classical
  have hk : k ≤ ((G.neighborFinset v).erase x).card := by
    have := Finset.pred_card_le_card_erase (s := G.neighborFinset v) (a := x)
    rw [card_neighborFinset_eq_degree] at this
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin k) (β := (G.neighborFinset v).erase x) (by simpa using hk)
  refine ⟨fun i ↦ f i, Subtype.val_injective.comp f.injective, fun i ↦ ?_, fun i ↦ ?_⟩
  · exact (mem_neighborFinset ..).1 (Finset.mem_of_mem_erase (f i).property)
  · exact Finset.ne_of_mem_erase (f i).property

/-- **`k` distinct neighbours of `v`, indexed by `Fin k`, from a degree of at least `k`.** -/
theorem exists_injective_adj_of_le_degree {V : Type*} {G : SimpleGraph V} {v : V}
    [Fintype (G.neighborSet v)] {k : ℕ} (hv : k ≤ G.degree v) :
    ∃ c : Fin k → V, Function.Injective c ∧ ∀ i, G.Adj v (c i) := by
  classical
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin k)
    (β := G.neighborFinset v) (by simpa [card_neighborFinset_eq_degree] using hv)
  exact ⟨fun i ↦ f i, Subtype.val_injective.comp f.injective, fun i ↦
    (mem_neighborFinset ..).1 (f i).property⟩

/-- A vertex has at least two neighbours exactly when its degree exceeds `1`. -/
theorem neighborSet_nontrivial_iff_one_lt_degree {V : Type*} {G : SimpleGraph V}
    (v : V) [Fintype (G.neighborSet v)] :
    (G.neighborSet v).Nontrivial ↔ 1 < G.degree v := by
  rw [← card_neighborFinset_eq_degree, Finset.one_lt_card_iff_nontrivial, ← Finset.nontrivial_coe,
    coe_neighborFinset]

/-- **Two distinct neighbours of `v` other than a given vertex `x`, from a degree of at least
three.** -/
theorem exists_adj_adj_ne_of_three_le_degree {V : Type*}
    {G : SimpleGraph V} {v : V} [Fintype (G.neighborSet v)] (hv : 3 ≤ G.degree v) (x : V) :
    ∃ a b, G.Adj v a ∧ G.Adj v b ∧ a ≠ b ∧ a ≠ x ∧ b ≠ x := by
  obtain ⟨c, hc, hadj, hne⟩ := G.exists_injective_adj_ne_of_lt_degree (k := 2) hv x
  exact ⟨c 0, c 1, hadj 0, hadj 1, hc.ne zero_ne_one, hne 0, hne 1⟩

/-- A group acting by graph automorphisms preserves degrees: `g • i` has the same degree as `i`
whenever both neighbour sets are finite. -/
theorem degree_smul {V : Type*} {G : SimpleGraph V} {Γ : Type*} [Group Γ] [MulAction Γ V]
    (hact : ∀ (g : Γ) ⦃i j : V⦄, G.Adj i j → G.Adj (g • i) (g • j)) (g : Γ) (i : V)
    [Fintype (G.neighborSet i)] [Fintype (G.neighborSet (g • i))] :
    G.degree (g • i) = G.degree i := by
  let e : G ≃g G :=
    { MulAction.toPerm g with
      map_rel_iff' := ⟨fun h ↦ by simpa using hact g⁻¹ h, fun h ↦ hact g h⟩ }
  -- `e i` is `g • i` by definition, so the instance for `g • i` serves for `e i`.
  let : Fintype (G.neighborSet (e i)) := ‹Fintype (G.neighborSet (g • i))›
  exact e.degree_eq i

/-- A pretransitive action preserving adjacency gives equal degrees at any two vertices with
finite neighbour sets. -/
theorem degree_eq_of_pretransitive {V : Type*} {G : SimpleGraph V} {Γ : Type*} [Group Γ]
    [MulAction Γ V] [MulAction.IsPretransitive Γ V]
    (hact : ∀ (g : Γ) ⦃i j : V⦄, G.Adj i j → G.Adj (g • i) (g • j))
    (i j : V) [Fintype (G.neighborSet i)] [Fintype (G.neighborSet j)] :
    G.degree i = G.degree j := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq Γ i j
  exact (degree_smul hact g i).symm

open Finset in
/-- A vertex `v` outside `s` has `#s` neighbours in `s` in `G` and `Gᶜ` together:
`#{w ∈ s | G.Adj v w} + #{w ∈ s | Gᶜ.Adj v w} = #s`, since `v` is adjacent to each vertex of
`s` in exactly one of `G` and `Gᶜ`. -/
theorem card_filter_adj_add_card_filter_compl_adj {V : Type*} {G : SimpleGraph V}
    [DecidableEq V] [DecidableRel G.Adj] {s : Finset V} {v : V} (hv : v ∉ s) :
    #{w ∈ s | G.Adj v w} + #{w ∈ s | Gᶜ.Adj v w} = #s := by
  rw [← card_filter_add_card_filter_not (s := s) (G.Adj v)]
  congr 2
  refine filter_congr fun w hw ↦ ?_
  simp [compl_adj, show v ≠ w from fun hvw ↦ hv (hvw ▸ hw)]

open Finset in
/-- **The handshake lemma for a regular graph**: a `d`-regular graph on `n` vertices has `e` edges
with `2 e = n d`. -/
theorem IsRegularOfDegree.two_mul_card_edgeFinset {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {d : ℕ} (h : G.IsRegularOfDegree d) :
    2 * #G.edgeFinset = Fintype.card V * d := by
  rw [← sum_degrees_eq_twice_card_edges]
  simp [h.degree_eq]

open Finset in
/-- A `d`-regular graph with `d ≥ 2` has at least as many edges as vertices. -/
theorem IsRegularOfDegree.card_le_card_edgeFinset {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {d : ℕ} (h : G.IsRegularOfDegree d) (hd : 2 ≤ d) :
    Fintype.card V ≤ #G.edgeFinset := by
  have h₁ := h.two_mul_card_edgeFinset
  have h₂ : Fintype.card V * 2 ≤ Fintype.card V * d := Nat.mul_le_mul_left _ hd
  omega

open Finset in
/-- A graph that is not regular has minimum degree strictly below its average degree:
`n δ < 2 e` for `n` vertices and `e` edges. -/
theorem card_mul_minDegree_lt_two_mul_card_edgeFinset {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] (h : ¬ ∃ d : ℕ, G.IsRegularOfDegree d) :
    Fintype.card V * G.minDegree < 2 * #G.edgeFinset := by
  obtain ⟨v, hv⟩ : ∃ v, G.minDegree < G.degree v := by
    by_contra! hle
    exact h ⟨G.minDegree, fun v ↦ le_antisymm (hle v) (G.minDegree_le_degree v)⟩
  rw [← sum_degrees_eq_twice_card_edges, ← smul_eq_mul, ← card_univ, ← sum_const]
  exact sum_lt_sum (fun w _ ↦ G.minDegree_le_degree w) ⟨v, mem_univ v, hv⟩

open Finset in
/-- A graph whose degrees are bounded, vertex by vertex under a bijection `e`, by those of another
graph has at most as many edges. -/
theorem card_edgeFinset_le_of_degree_le {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : V ≃ W)
    (h : ∀ v, G.degree v ≤ H.degree (e v)) : #G.edgeFinset ≤ #H.edgeFinset := by
  have : ∑ v, G.degree v ≤ ∑ v, H.degree (e v) := sum_le_sum fun v _ ↦ h v
  rw [e.sum_comp fun w ↦ H.degree w, sum_degrees_eq_twice_card_edges,
    sum_degrees_eq_twice_card_edges] at this
  omega

open Finset in
/-- If the degrees of a graph are bounded, vertex by vertex under a bijection `e`, by those of
another graph with at most as many edges, then the degrees agree. -/
theorem degree_eq_of_degree_le_of_card_edgeFinset_le {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : V ≃ W)
    (h : ∀ v, G.degree v ≤ H.degree (e v)) (hE : #H.edgeFinset ≤ #G.edgeFinset) (v : V) :
    G.degree v = H.degree (e v) := by
  have hsum : ∑ v, G.degree v = ∑ v, H.degree (e v) := by
    rw [e.sum_comp fun w ↦ H.degree w, sum_degrees_eq_twice_card_edges,
      sum_degrees_eq_twice_card_edges, card_edgeFinset_le_of_degree_le e h |>.antisymm hE]
  exact (sum_eq_sum_iff_of_le fun v _ ↦ h v).mp hsum v (mem_univ v)

end SimpleGraph
