/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Pretransitive
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Order.BigOperators.Sum.Min
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.Finite
import TauCeti.Combinatorics.SimpleGraph.Walk.Maps

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Vertex degrees, conjugate degrees and graph actions

A vertex of degree at least `k` has `k` distinct neighbours, and a vertex of degree greater than
`k` keeps `k` distinct neighbours after any single vertex is set aside. For `k = 2` this is the
step that grows a branch vertex into a star: the vertex set aside is the neighbour already used,
for instance the next vertex along a path, and the two remaining neighbours are new leaves.

A group action preserving adjacency preserves the degree of every vertex with a finite neighbour
set, without requiring a finite vertex set; a pretransitive one makes all such degrees equal.

A vertex outside a finite set `s` has, among the vertices of `s`, as many neighbours in `G` and in
`Gᶜ` together as `s` has vertices: the degree count behind `SimpleGraph.degree_compl`, relative to
`s`. A vertex with a neighbour outside `s` has fewer neighbours in `s` than its degree. So in a
preconnected graph whose degrees are at most `k`, a nonempty finite set missing some vertex
contains a vertex with fewer than `k` neighbours in it: the greedy step of colouring arguments.

The *conjugate degree sequence* is `d*ᵢ = #{x | i ≤ d(x)}`, the conjugate partition of the degree
sequence. Its partial sums are `d*₁ + ⋯ + d*ₜ = ∑ₓ min(t, d(x))`, and its sum over
`i = 1, …, n` is twice the number of edges of a graph on `n` vertices.

For any vertex `v` of a finite graph, splitting the degree sum `∑ u, d(u) = 2m` along the
closed neighbourhood of `v` yields the identity
`∑ u ∈ G.neighborFinset v, d(u) + ∑ u ∈ (insert v (G.neighborFinset v))ᶜ, (d(u) - 1) = 2m - n + 1`
over any commutative ring (`SimpleGraph.sum_neighborFinset_degree_add_sum_compl`).

## Main definitions

* `SimpleGraph.conjDegree G i`: the number of vertices of degree at least `i`.

## Main results

* `SimpleGraph.sum_conjDegree`: the conjugate degrees sum to twice the number of edges.
* `SimpleGraph.sum_conjDegree_eq_sum_min`: `d*₁ + ⋯ + d*ₜ = ∑ₓ min(t, d(x))`.
* `SimpleGraph.conjDegree_eq_card`: `d*_q = #K` when exactly the vertices of `K` have degree at
  least `q`.
* `SimpleGraph.conjDegree_compl_add`: `d*ᵢ(Gᶜ) + d*ⱼ(G) = n` whenever `i + j = n`.
* `SimpleGraph.conjDegree_induce_compl_singleton_of_isIsolated`: deleting an isolated vertex
  does not change the conjugate degrees `d*ᵢ` for `i ≥ 1`.
* `SimpleGraph.degree_smul`: a graph action preserves degrees.
* `SimpleGraph.degree_eq_of_pretransitive`: a pretransitive graph action makes degrees equal.
* `SimpleGraph.neighborSet_nontrivial_iff_one_lt_degree`: a vertex has at least two neighbours
  exactly when its degree exceeds `1`.
* `SimpleGraph.exists_neighborSet_eq_singleton_iff_degree_eq_one`,
  `SimpleGraph.neighborSet_eq_singleton_iff_adj_and_degree_eq_one`: the neighbour set is a
  singleton exactly when the degree is one.
* `SimpleGraph.exists_injective_adj_ne_of_lt_degree`: a vertex of degree greater than `k` has an
  injective `Fin k`-indexed family of neighbours, all different from any given vertex.
* `SimpleGraph.exists_adj_adj_ne_of_three_le_degree`: the case `k = 2`, as two distinct
  neighbours.
* `SimpleGraph.exists_injective_adj_of_le_degree`: a vertex of degree at least `k` has an
  injective `Fin k`-indexed family of neighbours.
* `SimpleGraph.card_filter_adj_add_card_filter_compl_adj`: the neighbours in `s` of a vertex
  outside `s`, in `G` and in `Gᶜ`, number `#s` together.
* `SimpleGraph.IsRegularOfDegree.bddAbove_range_degree`: the degrees of a regular graph are
  bounded.
* `SimpleGraph.IsRegularOfDegree.succ_le_card`: a `k`-regular graph with a vertex has at
  least `k + 1` vertices.
* `SimpleGraph.Connected.isRegularOfDegree_one_iff`: a connected graph is regular of degree one
  exactly when it has two vertices.
* `SimpleGraph.card_filter_adj_le_degree`, `SimpleGraph.card_filter_adj_lt_degree`: a vertex has
  at most its degree many neighbours in a finite set `s`, and fewer when it has a neighbour
  outside `s`; `SimpleGraph.card_filter_adj_add_card_filter_adj_le_degree` bounds its neighbours
  in two disjoint finite sets together by its degree.
* `SimpleGraph.Preconnected.exists_card_filter_adj_lt_of_notMem`: in a preconnected graph whose
  degrees are at most `k`, a nonempty finite set missing some vertex contains a vertex with fewer
  than `k` neighbours in it; `SimpleGraph.exists_card_filter_adj_add_card_filter_adj_lt` is the
  same step relative to a finite set `t` whose deletion leaves the graph preconnected, counting
  neighbours in `t` too.
* `SimpleGraph.IsRegularOfDegree.two_mul_card_edgeFinset`: a `d`-regular graph on `n` vertices has
  `2 e = n d` edges, so for `d ≥ 2` it has at least as many edges as vertices
  (`SimpleGraph.IsRegularOfDegree.card_le_card_edgeFinset`).
* `SimpleGraph.card_mul_lt_two_mul_card_edgeFinset`: a graph on `n` vertices with `e` edges in which
  every degree is at least `d`, and which is not `d`-regular, has `n d < 2 e`.
* `SimpleGraph.card_mul_minDegree_lt_two_mul_card_edgeFinset`: a graph on `n` vertices with `e`
  edges that is not regular has `n δ < 2 e`, so its minimum degree is below its average degree.
* `SimpleGraph.card_edgeFinset_le_of_degree_le`: a graph whose degrees are bounded, under a
  bijection of the vertices, by those of another graph has at most as many edges, and
  `SimpleGraph.degree_eq_of_degree_le_of_card_edgeFinset_le`: if it has at least as many edges,
  the degrees agree.

## References

The definition of `SimpleGraph.conjDegree` and the statement of `SimpleGraph.sum_conjDegree`
follow B. Braams's [lean-ASGT](https://github.com/bjbraams/lean-ASGT),
`ASGT/LaplacianSpectra/Bounds.lean`. The proofs here are new.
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

section

variable {V : Type*} {G : SimpleGraph V}

/-- Let `p` be a path from `u` to `v`, with a neighbour `a` of `u` and a neighbour `b ≠ a` of `v`
off the path. A vertex `s` of the path with a further neighbour `n` off the path, other than `a`
and `b`, has three distinct neighbours. -/
private theorem Walk.IsPath.exists_three_adj {u v a b s n : V} {p : G.Walk u v} (hp : p.IsPath)
    (hua : G.Adj u a) (hvb : G.Adj v b) (hab : a ≠ b) (ha : a ∉ p.support) (hb : b ∉ p.support)
    (hs : s ∈ p.support) (hsn : G.Adj s n) (hn : n ∉ p.support) (hna : n ≠ a) (hnb : n ≠ b) :
    ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ G.Adj s x ∧ G.Adj s y ∧ G.Adj s z := by
  induction p generalizing a with
  | nil =>
    rw [Walk.support_nil, List.mem_singleton] at hs
    subst hs
    exact ⟨a, b, n, hab, hna.symm, hnb.symm, hua, hvb, hsn⟩
  | @cons u u' v huu' p ih =>
    rw [Walk.cons_isPath_iff] at hp
    simp only [Walk.support_cons, List.mem_cons, not_or] at ha hb hs hn
    rcases hs with rfl | hs
    · exact ⟨a, u', n, fun h ↦ ha.2 (h ▸ p.start_mem_support),
        hna.symm, fun h ↦ hn.2 (h ▸ p.start_mem_support), hua, huu', hsn⟩
    · exact ih hp.1 huu'.symm hvb (fun h ↦ hb.1 h.symm) hp.2 hb.2 hs hn.2 hn.1

/-- With `p` as in `Walk.IsPath.exists_three_adj`, a walk avoiding `a` and `b` from a vertex `s`
to the path, where `s` has a neighbour `n` off the path other than `a` and `b`, leads to a vertex
on `p` with three distinct neighbours. -/
private theorem Walk.IsPath.exists_three_adj_of_walk {u v a b s t n : V} {p : G.Walk u v}
    (hp : p.IsPath) (hua : G.Adj u a) (hvb : G.Adj v b) (hab : a ≠ b) (ha : a ∉ p.support)
    (hb : b ∉ p.support) (q : G.Walk s t) (ht : t ∈ p.support) (hqa : a ∉ q.support)
    (hqb : b ∉ q.support) (hsn : G.Adj s n) (hn : n ∉ p.support) (hna : n ≠ a) (hnb : n ≠ b) :
    ∃ w ∈ p.support, ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ G.Adj w x ∧ G.Adj w y ∧ G.Adj w z := by
  induction q generalizing n with
  | nil => exact ⟨_, ht, hp.exists_three_adj hua hvb hab ha hb ht hsn hn hna hnb⟩
  | @cons s s' t hss' q ih =>
    simp only [Walk.support_cons, List.mem_cons, not_or] at hqa hqb
    by_cases hs : s ∈ p.support
    · exact ⟨s, hs, hp.exists_three_adj hua hvb hab ha hb hs hsn hn hna hnb⟩
    · exact ih ht hqa.2 hqb.2 hss'.symm hs (Ne.symm hqa.1) (Ne.symm hqb.1)

/-- If a connected vertex set `B` has three distinct outside neighbours `l₁`, `l₂`, `l₃`, adjacent
to `b₁`, `b₂`, `b₃ ∈ B`, then some vertex in `B` has three distinct neighbours. -/
theorem Connected.exists_three_le_encard_neighborSet {B : Set V} (hB : (G.induce B).Connected)
    {b₁ b₂ b₃ l₁ l₂ l₃ : V} (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) (hb₃ : b₃ ∈ B) (hl₁ : l₁ ∉ B)
    (hl₂ : l₂ ∉ B) (hl₃ : l₃ ∉ B) (h₁ : G.Adj b₁ l₁) (h₂ : G.Adj b₂ l₂) (h₃ : G.Adj b₃ l₃)
    (h₁₂ : l₁ ≠ l₂) (h₁₃ : l₁ ≠ l₃) (h₂₃ : l₂ ≠ l₃) :
    ∃ w ∈ B, 3 ≤ (G.neighborSet w).encard := by
  classical
  let f : G.induce B →g G := (Embedding.induce B).toHom
  -- walks of `G.induce B`, mapped to `G`, stay in `B`
  have hsupp : ∀ {x y : B} (r : (G.induce B).Walk x y), ∀ z ∈ (r.map f).support, z ∈ B :=
    fun r ↦ r.forall_mem_support_map_induce
  let p := (hB.preconnected ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩).some.toPath
  let q := (hB.preconnected ⟨b₃, hb₃⟩ ⟨b₁, hb₁⟩).some
  have hp : (p.val.map f).IsPath := Walk.IsPath.map Subtype.val_injective p.isPath
  -- the mapped walks run between `f ⟨bᵢ, _⟩`, which is `bᵢ` by the definition of `f`
  obtain ⟨w, hw, x, y, z, hxy, hxz, hyz, hx, hy, hz⟩ :=
    hp.exists_three_adj_of_walk h₁ h₂ h₁₂ (fun h ↦ hl₁ (hsupp _ _ h))
      (fun h ↦ hl₂ (hsupp _ _ h)) (q.map f) (Walk.start_mem_support _)
      (fun h ↦ hl₁ (hsupp _ _ h)) (fun h ↦ hl₂ (hsupp _ _ h)) h₃ (fun h ↦ hl₃ (hsupp _ _ h))
      h₁₃.symm h₂₃.symm
  refine ⟨w, hsupp _ _ hw, ?_⟩
  rw [← Set.encard_eq_three.2 ⟨x, y, z, hxy, hxz, hyz, rfl⟩]
  exact Set.encard_le_encard (by simp [Set.insert_subset_iff, hx, hy, hz])

end

/-- **`k` distinct neighbours of `v` other than a given vertex `x`, indexed by `Fin k`, from a
degree greater than `k`.** -/
theorem exists_injective_adj_ne_of_lt_degree {V : Type*} {G : SimpleGraph V} {v : V}
    [Fintype (G.neighborSet v)] {k : ℕ} (hv : k < G.degree v) (x : V) :
    ∃ c : Fin k → V, Function.Injective c ∧ (∀ i, G.Adj v (c i)) ∧ ∀ i, c i ≠ x := by
  classical
  have hk : k ≤ ((G.neighborFinset v).erase x).card := by
    have := Finset.card_sub_one_le_card_erase (s := G.neighborFinset v) (a := x)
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

/-- The neighbour set of `u` is a singleton exactly when `u` has degree one. -/
theorem exists_neighborSet_eq_singleton_iff_degree_eq_one {V : Type*} {G : SimpleGraph V} {u : V}
    [Fintype (G.neighborSet u)] : (∃ w, G.neighborSet u = {w}) ↔ G.degree u = 1 := by
  rw [← Set.ncard_eq_one, ncard_neighborSet]

/-- The only neighbour of `u` is `v` exactly when `u` is adjacent to `v` and has degree one. -/
theorem neighborSet_eq_singleton_iff_adj_and_degree_eq_one {V : Type*} {G : SimpleGraph V}
    {u v : V} [Fintype (G.neighborSet u)] :
    G.neighborSet u = {v} ↔ G.Adj u v ∧ G.degree u = 1 := by
  rw [← exists_neighborSet_eq_singleton_iff_degree_eq_one]
  constructor
  · intro h
    exact ⟨(G.mem_neighborSet u v).1 (h ▸ Set.mem_singleton v), v, h⟩
  · rintro ⟨huv, w, hw⟩
    have hvw : v = w := by
      simpa [hw] using (G.mem_neighborSet u v).2 huv
    rw [hw, hvw]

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

/-- The degrees of a regular graph are bounded. -/
theorem IsRegularOfDegree.bddAbove_range_degree {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {d : ℕ} (h : G.IsRegularOfDegree d) : BddAbove (Set.range (G.degree ·)) :=
  ⟨d, Set.forall_mem_range.2 fun x ↦ (h x).le⟩

/-- A `k`-regular graph with a vertex has at least `k + 1` vertices. -/
theorem IsRegularOfDegree.succ_le_card {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {k : ℕ} (h : G.IsRegularOfDegree k) (v : V) :
    k + 1 ≤ Fintype.card V :=
  h.degree_eq v ▸ G.degree_lt_card_verts v

open Set in
/-- A connected graph is regular of degree one exactly when it has two vertices. -/
theorem Connected.isRegularOfDegree_one_iff {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) :
    G.IsRegularOfDegree 1 ↔ Nat.card V = 2 := by
  constructor
  · intro h
    obtain ⟨v⟩ := hG.nonempty
    obtain ⟨w, hvw, hw⟩ := degree_eq_one_iff_existsUnique_adj.mp (h v)
    obtain ⟨v', -, hv'⟩ := degree_eq_one_iff_existsUnique_adj.mp (h w)
    -- The edge `vw` is closed under adjacency, so it contains every vertex.
    have huniv : ({v, w} : Set V) = univ := eq_univ_of_forall fun x ↦
      (hG.preconnected v x).imp_of_adj (p := (· ∈ ({v, w} : Set V))) (by
        rintro a b hab (rfl | rfl)
        · exact .inr (hw b hab)
        · exact .inl ((hv' b hab).trans (hv' v hvw.symm).symm)) (.inl rfl)
    rw [← ncard_univ, ← huniv, ncard_pair hvw.ne]
  · intro h v
    have : Finite V := Nat.finite_of_card_ne_zero (by omega)
    have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    have h1 := hG.preconnected.degree_pos_of_nontrivial v
    have h2 := ncard_lt_card (s := G.neighborSet v) fun hv ↦
      G.irrefl ((G.mem_neighborSet v v).mp (hv ▸ mem_univ v))
    rw [ncard_neighborSet, h] at h2
    omega

open Finset in
/-- A vertex has at most its degree many neighbours in a finite set `s`. -/
theorem card_filter_adj_le_degree {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj] (v : V)
    [Fintype (G.neighborSet v)] (s : Finset V) : #{w ∈ s | G.Adj v w} ≤ G.degree v := by
  rw [← card_neighborFinset_eq_degree]
  exact card_le_card fun w hw ↦ (G.mem_neighborFinset v w).2 (mem_filter.1 hw).2

open Finset in
/-- A vertex has at most its degree many neighbours in two disjoint finite sets `r` and `t`
together. -/
theorem card_filter_adj_add_card_filter_adj_le_degree {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] (v : V) [Fintype (G.neighborSet v)] {r t : Finset V}
    (hrt : Disjoint r t) : #{z ∈ r | G.Adj v z} + #{z ∈ t | G.Adj v z} ≤ G.degree v := by
  classical
  rw [← card_union_of_disjoint (disjoint_filter_filter hrt), ← filter_union]
  exact card_filter_adj_le_degree v _

open Finset in
/-- A vertex with a neighbour outside a finite set `s` has fewer than its degree many neighbours
in `s`. -/
theorem card_filter_adj_lt_degree {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {v w : V} [Fintype (G.neighborSet v)] {s : Finset V} (hvw : G.Adj v w) (hw : w ∉ s) :
    #{z ∈ s | G.Adj v z} < G.degree v := by
  rw [← card_neighborFinset_eq_degree]
  refine card_lt_card ((ssubset_iff_of_subset fun z hz ↦ ?_).2 ⟨w, by simpa using hvw, ?_⟩)
  · exact (G.mem_neighborFinset v z).2 (mem_filter.1 hz).2
  · simp [hw]

open Finset in
/-- In a preconnected graph whose degrees are at most `k`, a nonempty finite set of vertices that
misses some vertex contains a vertex with fewer than `k` neighbours in the set. -/
theorem Preconnected.exists_card_filter_adj_lt_of_notMem {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] [G.LocallyFinite] {k : ℕ} (hG : G.Preconnected)
    (hk : ∀ v, G.degree v ≤ k) {r : Finset V} (hr : r.Nonempty) {c : V} (hc : c ∉ r) :
    ∃ x ∈ r, #{z ∈ r | G.Adj x z} < k := by
  obtain ⟨a, ha⟩ := hr
  obtain ⟨v, hv, w, hw, hvw⟩ := hG.exists_adj_of_mem_of_notMem (s := (r : Set V)) ha hc
  exact ⟨v, hv, (card_filter_adj_lt_degree hvw hw).trans_le (hk v)⟩

open Finset in
/-- Let deleting a finite set `t` of vertices leave a preconnected graph whose degrees, in `G`, are
at most `k`. If a nonempty finite set `r` disjoint from `t` misses a vertex outside `t`, then some
vertex of `r` has fewer than `k` neighbours in `r` and `t` together. -/
theorem exists_card_filter_adj_add_card_filter_adj_lt {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] [G.LocallyFinite] {k : ℕ} (hk : ∀ v, G.degree v ≤ k) {t r : Finset V}
    (hG : (G.induce (t : Set V)ᶜ).Preconnected) (hrt : Disjoint r t) {a b : V} (ha : a ∈ r)
    (hbt : b ∉ t) (hbr : b ∉ r) :
    ∃ x ∈ r, #{z ∈ r | G.Adj x z} + #{z ∈ t | G.Adj x z} < k := by
  classical
  obtain ⟨x, hx, y, hy, hxy⟩ := hG.exists_adj_of_mem_of_notMem
    (a := ⟨a, Finset.disjoint_left.1 hrt ha⟩) (b := ⟨b, hbt⟩) (s := {z | z.val ∈ r}) ha hbr
  have hyt : y.val ∉ r ∪ t := by
    simpa [not_or] using ⟨hy, y.property⟩
  refine ⟨x, hx, ?_⟩
  rw [← card_union_of_disjoint (disjoint_filter_filter hrt), ← filter_union]
  exact (card_filter_adj_lt_degree (G := G) hxy hyt).trans_le (hk x)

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
/-- A graph on `n` vertices with `e` edges in which every degree is at least `d`, and which is not
`d`-regular, has `n d < 2 e`. -/
theorem card_mul_lt_two_mul_card_edgeFinset {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {d : ℕ} (hd : ∀ v, d ≤ G.degree v) (h : ¬ G.IsRegularOfDegree d) :
    Fintype.card V * d < 2 * #G.edgeFinset := by
  obtain ⟨v, hv⟩ := not_forall.1 h
  rw [← sum_degrees_eq_twice_card_edges, ← smul_eq_mul, ← card_univ, ← sum_const]
  exact sum_lt_sum (fun w _ ↦ hd w) ⟨v, mem_univ v, (hd v).lt_of_ne' hv⟩

open Finset in
/-- A graph that is not regular has minimum degree strictly below its average degree:
`n δ < 2 e` for `n` vertices and `e` edges. -/
theorem card_mul_minDegree_lt_two_mul_card_edgeFinset {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] (h : ¬ ∃ d : ℕ, G.IsRegularOfDegree d) :
    Fintype.card V * G.minDegree < 2 * #G.edgeFinset :=
  card_mul_lt_two_mul_card_edgeFinset G.minDegree_le_degree fun hd ↦ h ⟨_, hd⟩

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

/-! ### Conjugate degrees -/

section ConjDegree

open Finset

variable {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]

/-- The conjugate degree `d*ᵢ`: the number of vertices of degree at least `i`. -/
def conjDegree (i : ℕ) : ℕ := #{x | i ≤ G.degree x}

theorem conjDegree_def (i : ℕ) : G.conjDegree i = #{x | i ≤ G.degree x} := (rfl)

@[simp]
theorem conjDegree_zero : G.conjDegree 0 = Fintype.card V := by
  simp [conjDegree_def]

/-- The conjugate degree `d*ᵢ` vanishes for `i` at least the number of vertices, since every
degree is less than the number of vertices. -/
theorem conjDegree_eq_zero_of_card_le {i : ℕ} (hi : Fintype.card V ≤ i) : G.conjDegree i = 0 := by
  rw [conjDegree_def, card_eq_zero, filter_eq_empty_iff]
  exact fun x _ ↦ not_le.2 ((G.degree_lt_card_verts x).trans_le hi)

/-- The conjugate degrees are nonincreasing. -/
theorem conjDegree_antitone : Antitone G.conjDegree := fun _ _ hij ↦
  card_le_card (monotone_filter_right _ fun _ _ h ↦ hij.trans h)

/-- A conjugate degree is at most the number of vertices. -/
theorem conjDegree_le_card (i : ℕ) : G.conjDegree i ≤ Fintype.card V :=
  card_le_univ _

/-- If the vertices of `K` have degree at least `q` and the other vertices degree less than `q`,
then the conjugate degree `d*_q` is `#K`. -/
theorem conjDegree_eq_card {K : Finset V} {q : ℕ} (hin : ∀ v ∈ K, q ≤ G.degree v)
    (hout : ∀ v ∉ K, G.degree v < q) : G.conjDegree q = #K := by
  rw [conjDegree_def]
  congr 1
  ext v
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun hv ↦ by_contra fun hvK ↦ (hout v hvK).not_ge hv, hin v⟩

/-- The sum `d*₁ + ⋯ + d*ₜ` of the first `t` conjugate degrees is `∑ₓ min(t, d(x))`. -/
theorem sum_conjDegree_eq_sum_min (t : ℕ) :
    ∑ i ∈ range t, G.conjDegree (i + 1) = ∑ x, min t (G.degree x) := by
  simpa only [conjDegree_def, ← Nat.lt_iff_add_one_le] using
    (sum_min_eq_sum_range_card_filter_lt univ (fun x ↦ G.degree x) t).symm

/-- The sum of the first `t` conjugate degrees is twice the number of edges once `t` is at least
`n - 1`, for a graph on `n` vertices: then `d*ᵢ = 0` for `i > t`. -/
theorem sum_conjDegree_of_card_le_add_one {t : ℕ} (ht : Fintype.card V ≤ t + 1) :
    ∑ i ∈ range t, G.conjDegree (i + 1) = 2 * #G.edgeFinset := by
  rw [← G.sum_degrees_eq_twice_card_edges, sum_conjDegree_eq_sum_min]
  exact sum_congr rfl fun x _ ↦ min_eq_right (by have := G.degree_lt_card_verts x; omega)

/-- **The conjugate degrees sum to twice the number of edges**: `∑_{i = 1}^n d*ᵢ = 2m` for a
graph with `n` vertices and `m` edges. -/
theorem sum_conjDegree :
    ∑ i ∈ range (Fintype.card V), G.conjDegree (i + 1) = 2 * #G.edgeFinset :=
  G.sum_conjDegree_of_card_le_add_one (Nat.le_succ _)

variable [DecidableEq V] in
/-- Deleting an isolated vertex `x` does not change the conjugate degrees `d*ᵢ` for `i ≥ 1`. -/
theorem conjDegree_induce_compl_singleton_of_isIsolated {x : V} (hx : G.IsIsolated x)
    (i : ℕ) :
    (G.induce {x}ᶜ).conjDegree (i + 1) = G.conjDegree (i + 1) := by
  have hdeg (y : ({x}ᶜ : Set V)) : (G.induce {x}ᶜ).degree y = G.degree y := by
    rw [degree_induce_compl_singleton, ite_eq_right fun h ↦ hx y h.symm, Nat.sub_zero]
  rw [conjDegree_def, conjDegree_def]
  refine card_bij (fun y _ ↦ (y : V)) (fun y hy ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    fun y hy ↦ ⟨⟨y, Set.mem_compl_singleton_iff.2 fun hyx ↦ ?_⟩, ?_, rfl⟩
  · simpa only [mem_filter, mem_univ, true_and, hdeg] using hy
  · rw [mem_filter, hyx, hx.degree_eq_zero] at hy
    omega
  · simpa only [mem_filter, mem_univ, true_and, hdeg] using hy

variable [DecidableEq V] in
/-- **Conjugate degrees of the complement**: `d*ᵢ(Gᶜ) + d*ⱼ(G) = n` whenever `i + j = n`, since a
vertex has degree at least `i` in `Gᶜ` exactly when it has degree less than `j` in `G`. -/
theorem conjDegree_compl_add {i j : ℕ} (h : i + j = Fintype.card V) :
    Gᶜ.conjDegree i + G.conjDegree j = Fintype.card V := by
  have hf : filter (fun y ↦ i ≤ Gᶜ.degree y) univ = filter (fun y ↦ ¬j ≤ G.degree y) univ := by
    ext y
    have := G.degree_lt_card_verts y
    simp only [mem_filter, mem_univ, true_and, degree_compl]
    omega
  rw [conjDegree_def, conjDegree_def, hf, add_comm, card_filter_add_card_filter_not, card_univ]

end ConjDegree


open Finset in
/-- The degrees of the neighbours of `v` add up to `2m - n + 1` minus the sum of `d(u) - 1`
over the vertices `u` outside the closed neighbourhood of `v`. -/
theorem sum_neighborFinset_degree_add_sum_compl {V R : Type*} [CommRing R] [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    ∑ u ∈ G.neighborFinset v, (G.degree u : R) +
        ∑ u ∈ (insert v (G.neighborFinset v))ᶜ, ((G.degree u : R) - 1) =
      2 * #G.edgeFinset - Fintype.card V + 1 := by
  have hsum : ∑ u, (G.degree u : R) = 2 * #G.edgeFinset := by
    simpa [Nat.cast_sum] using congrArg ((↑) : ℕ → R) G.sum_degrees_eq_twice_card_edges
  have hcard : (#(insert v (G.neighborFinset v))ᶜ : R) = Fintype.card V - (G.degree v + 1) := by
    rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ _),
      Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v), card_neighborFinset_eq_degree,
      Nat.cast_succ]
  rw [← Finset.sum_add_sum_compl (insert v (G.neighborFinset v)),
    Finset.sum_insert (G.notMem_neighborFinset_self v)] at hsum
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard, ← hsum]
  ring

end SimpleGraph
