/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Digraph.Arborescence
public import TauCeti.Combinatorics.Quiver.UnderlyingGraph
public import TauCeti.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.Combinatorics.SimpleGraph.RootedForest
public import Mathlib.Combinatorics.SimpleGraph.Metric
import TauCeti.Combinatorics.SimpleGraph.Finite
import TauCeti.Combinatorics.SimpleGraph.Prufer
import TauCeti.Dynamics.ForwardOrbit

/-!
# Forgetting the directions of an arborescence

The graph `TauCeti.parentGraph r p` has the unordered edges `{v, p v}` for `v ≠ r`.
If `p` is an arborescence converging to `r`, this graph is a tree. Conversely, every tree
has exactly one parent-function arborescence converging to a specified root whose arcs
are edges of the tree. Thus forgetting directions gives a bijection between these
arborescences and trees on the same vertex type, so by Cayley's formula there are `n ^ (n - 2)`
arborescences converging to any root of a vertex type with `n` elements.

A function that vanishes at the root and increases by one along every parent arc measures the
graph distance from the root, and the degree of a vertex counts its children together with its
parent when it is not the root. The number of children of `v` read from distances,
`SimpleGraph.childCount`, is the number of vertices other than the root with parent `v`.

The nonroot vertices also biject with the edges of the resulting tree. Consequently,
the product of symmetric arc weights agrees with the product of the unordered edge
weights. These correspondences explain the relation between directed and undirected
weighted spanning-tree enumerations.

For an arbitrary finite graph `G`, the arborescences whose parent arcs are edges of `G` correspond
in the same way to the spanning trees of `G`. On the vertex type `Option V` with root `none`, an
arborescence is given by its restriction `p : V → Option V`, which is a rooted forest on `V`: `p v`
is the parent of `v`, or `none` if `v` is a root. Joining each `v` to `p v` thus identifies the
rooted forests on `V` with trees on `Option V`, and the roots become the neighbours of `none`.

## Main results

* `TauCeti.arborescenceEquivTree`: arborescences converging to `r` correspond to trees.
* `SimpleGraph.numSpanningTrees_top`: Cayley's formula, that the complete graph on `n ≥ 1` vertices
  has `n ^ (n - 2)` spanning trees.
* `SimpleGraph.bijOn_image_spanningTrees`: arborescences along edges of `G` correspond to the
  spanning trees of `G`.
* `TauCeti.IsArborescence.treeStep_image`: moving the root of a tree from `r` to `r'` lets `r'` be
  the parent of `r` and keeps the parents of all vertices other than `r` and `r'`.
* `SimpleGraph.bijOn_image_some_spanningTrees`: rooted forests on `V`, as parent functions along
  edges of a graph `H` on `Option V`, correspond to the spanning trees of `H`;
  `SimpleGraph.bijOn_image_some_spanningTrees_neighbors_none` is the version with a given set of
  roots.
* `TauCeti.bijOn_image_some_spanningTrees_top_neighbors_none`: rooted forests on `V` with set of
  roots `R` correspond to the trees on `Option V` in which the neighbours of `none` are the vertices
  of `R`.

## References

* R. P. Stanley, *Topics in Algebraic Combinatorics*, draft of 1 February 2013,
  Example 10.6, p. 194.
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, Cambridge University Press, 1999, §5.3,
  pp. 23–25, where rooted forests are called planted forests.
* C. Defant, [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics)
  (Apache-2.0), commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`,
  `EnumerativeCombinatorics/Tree/PlantedForestGraph.lean`: an earlier formalization of rooted
  forests as parent functions `V → Option V`, whose theorem `bijOn_toGraph_roots` identifies them
  with acyclic graphs on `V` having one root in each component. The version here adjoins `none` as
  a vertex instead, and its proof goes through arborescences.
-/

public section

namespace TauCeti

variable {V : Type*} {r : V} {p q : V → V}

/-- The undirected graph of the parent arcs away from the root. Loops are discarded. -/
def parentGraph (r : V) (p : V → V) : SimpleGraph V :=
  SimpleGraph.fromRel fun a b ↦ a ≠ r ∧ p a = b

/-- An edge of the parent graph is a parent arc in either direction, with distinct ends. -/
@[simp]
theorem parentGraph_adj {a b : V} :
    (parentGraph r p).Adj a b ↔ a ≠ b ∧ ((a ≠ r ∧ p a = b) ∨ (b ≠ r ∧ p b = a)) :=
  SimpleGraph.fromRel_adj _ _ _

/-- Relabelling the vertices by a bijection relabels the parent graph. -/
theorem map_parentGraph {W : Type*} (r : V) (p : V → V) (e : V ≃ W) :
    (parentGraph r p).map e = parentGraph (e r) (e.conj p) := by
  ext a b
  obtain ⟨a, rfl⟩ := e.surjective a
  obtain ⟨b, rfl⟩ := e.surjective b
  rw [← e.coe_toEmbedding, SimpleGraph.map_adj_apply]
  simp

/-- Every nonroot vertex of an arborescence is adjacent to its parent. -/
theorem IsArborescence.adj_parentGraph (hp : IsArborescence r p) {v : V} (hv : v ≠ r) :
    (parentGraph r p).Adj v (p v) :=
  parentGraph_adj.mpr ⟨hp.ne_apply hv, .inl ⟨hv, rfl⟩⟩

/-- The parent graph of an arborescence is contained in `G` exactly when every parent arc is an
edge of `G`. -/
theorem IsArborescence.parentGraph_le_iff {G : SimpleGraph V} (hp : IsArborescence r p) :
    parentGraph r p ≤ G ↔ ∀ v, v ≠ r → G.Adj v (p v) := by
  refine ⟨fun h _ hv ↦ h (hp.adj_parentGraph hv), fun h a b hab ↦ ?_⟩
  rcases (parentGraph_adj.mp hab).2 with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
  · exact h a ha
  · exact (h b hb).symm

/-- Forgetting the directions of an arborescence gives a tree, even on an infinite vertex type. -/
theorem IsArborescence.isTree_parentGraph (hp : IsArborescence r p) :
    (parentGraph r p).IsTree := by
  obtain ⟨d, hd⟩ := Function.exists_height_of_forall_exists_iterate_eq hp.exists_iterate_eq
  let Q : _root_.Quiver V := ⟨fun a b ↦ PLift (a ≠ r ∧ p a = b)⟩
  have hgraph : @Quiver.underlyingGraph V Q = parentGraph r p := by
    ext a b
    simp [Quiver.underlyingGraph_adj, parentGraph_adj, Quiver.Hom, Q]
  refine ⟨(parentGraph r p).connected_iff_exists_forall_reachable.mpr ⟨r, fun v ↦ ?_⟩, ?_⟩
  · exact ((SimpleGraph.reachable_iff_reflTransGen _ _).mpr
      (hp.reflTransGen (fun _ hv ↦ hp.adj_parentGraph hv) v)).symm
  · rw [← hgraph]
    exact @Quiver.isAcyclic_underlyingGraph_of_lt V Q ℕ _ _ d
      (fun _ _ e _ ↦ e.down.2 ▸ hd _ e.down.1)
      (fun _ _ _ e f _ _ ↦ e.down.2.symm.trans f.down.2)

/-- The unordered parent edges of an arborescence are indexed without repetition by its
nonroot vertices. -/
noncomputable def IsArborescence.parentEdgeEquiv (hp : IsArborescence r p) :
    {v : V // v ≠ r} ≃ (parentGraph r p).edgeSet :=
  Equiv.ofBijective (fun v ↦ ⟨s(v.val, p v.val), hp.adj_parentGraph v.property⟩) <| by
    constructor
    · intro a b h
      rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with h | h
      · exact Subtype.ext h.1
      · exact (hp.apply_apply_ne a.property ((congrArg p h.2).trans h.1.symm)).elim
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b =>
        rcases parentGraph_adj.mp he with ⟨_, ⟨ha, hab⟩ | ⟨hb, hba⟩⟩
        · exact ⟨⟨a, ha⟩, Subtype.ext (by simp [hab])⟩
        · exact ⟨⟨b, hb⟩, Subtype.ext (by simp [hba, Sym2.eq_swap])⟩

/-- The edge corresponding to a nonroot vertex is its unordered parent arc. -/
@[simp]
theorem IsArborescence.parentEdgeEquiv_apply (hp : IsArborescence r p) (v : {v : V // v ≠ r}) :
    (hp.parentEdgeEquiv v).val = s(v.val, p v.val) := (rfl)

/-- **Distances to the root.** If `d` vanishes at `r` and increases by one along every parent
arc `v → p v` with `v ≠ r`, then `d v` is the graph distance from `r` to `v` in the parent graph.
Such a height function exists exactly when iterating `p` from every vertex reaches `r`, in
particular for arborescences, and then `d v` counts the parent steps from `v` to `r`. -/
theorem dist_parentGraph_root {d : V → ℕ} (hr : d r = 0)
    (hd : ∀ v, v ≠ r → d v = d (p v) + 1) (v : V) :
    (parentGraph r p).dist r v = d v := by
  -- Along each edge the height changes by at most one, so every walk from `r` to `v` is at
  -- least `d v` long; following parents gives a walk of exactly that length.
  have hadj : ∀ {a b : V}, (parentGraph r p).Adj a b → d b ≤ d a + 1 := by
    intro a b hab
    rcases (parentGraph_adj.mp hab).2 with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
    · have := hd a ha
      omega
    · exact (hd b hb).le
  have hlow : ∀ {a b : V} (w : (parentGraph r p).Walk a b), d b ≤ d a + w.length := by
    intro a b w
    induction w with
    | nil => simp
    | cons hab _ ih =>
      have := hadj hab
      rw [SimpleGraph.Walk.length_cons]
      omega
  have hwalk : ∀ (n : ℕ) (v : V), d v = n → ∃ w : (parentGraph r p).Walk v r, w.length = n := by
    intro n
    induction n with
    | zero =>
      intro v hv
      obtain rfl : v = r := by
        by_contra hvr
        have := hd v hvr
        omega
      exact ⟨.nil, rfl⟩
    | succ n ih =>
      intro v hv
      have hvr : v ≠ r := by
        rintro rfl
        omega
      have hpv := hd v hvr
      obtain ⟨w, hw⟩ := ih (p v) (by omega)
      have hne : v ≠ p v := fun h ↦ by
        rw [← h] at hpv
        omega
      exact ⟨.cons (parentGraph_adj.mpr ⟨hne, .inl ⟨hvr, rfl⟩⟩) w, by simp [hw]⟩
  obtain ⟨w, hw⟩ := hwalk _ v rfl
  obtain ⟨w', hw'⟩ := w.reverse.reachable.exists_walk_length_eq_dist
  have hup := SimpleGraph.dist_le w.reverse
  have := hlow w'
  rw [SimpleGraph.Walk.length_reverse] at hup
  omega

/-- In the tree of an arborescence, a vertex other than the root is one step farther from the root
than its parent. -/
theorem IsArborescence.dist_parentGraph_eq_add_one (hp : IsArborescence r p) {v : V}
    (hv : v ≠ r) : (parentGraph r p).dist r v = (parentGraph r p).dist r (p v) + 1 := by
  have hT := hp.isTree_parentGraph
  induction hn : (parentGraph r p).dist r v using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    -- The neighbour `y` of `v` closer to the root is `p v`: otherwise `v` would be the parent of
    -- `y`, hence closer to the root than `y`.
    obtain ⟨y, ⟨hy, hlt⟩, -⟩ := hT.isAcyclic.existsUnique_adj_dist_lt (hT.connected r v) hv
    rcases (parentGraph_adj.1 hy).2 with ⟨-, rfl⟩ | ⟨hyr, rfl⟩
    · have := hT.dist_eq_dist_add_one_of_adj r hy
      omega
    · have := ih _ (hn ▸ hlt) hyr rfl
      omega

/-- If the root is its own parent, following parents `k` times from a vertex `v` leads to a vertex
at distance at most `k` from `v`. The inequality is strict when the root is reached in fewer than
`k` steps. -/
theorem dist_parentGraph_iterate_le (hr : p r = r) (k : ℕ) (v : V) :
    (parentGraph r p).dist v (p^[k] v) ≤ k := by
  refine ENat.toNat_le_of_le_natCast ?_
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Nat.cast_add_one]
    refine SimpleGraph.edist_triangle.trans
      (add_le_add ih (SimpleGraph.edist_le_one_iff_adj_or_eq.2 ?_))
    by_cases h : p^[k] v = p (p^[k] v)
    · exact .inr h
    · exact .inl (parentGraph_adj.2 ⟨h, .inl ⟨fun hv ↦ h (by rw [hv, hr]), rfl⟩⟩)

/-- Among parent maps fixing the root, the graph of an arborescence determines the parent map.
In fact, inclusion of the arborescence's graph already suffices. -/
theorem IsArborescence.eq_of_parentGraph_le (hp : IsArborescence r p) (hq : q r = r)
    (hle : parentGraph r p ≤ parentGraph r q) : p = q := by
  obtain ⟨d, hd⟩ := Function.exists_height_of_forall_exists_iterate_eq hp.exists_iterate_eq
  funext v
  induction hv : d v using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    by_cases hvr : v = r
    · simp [hvr, hp.apply_root, hq]
    · have hlt := hd v hvr
      rcases (parentGraph_adj.mp (hle (hp.adj_parentGraph hvr))).2 with h | h
      · exact h.2.symm
      · have heq := ih (d (p v)) (by omega) (p v) rfl
        exact (hp.apply_apply_ne hvr (heq.trans h.2)).elim

/-- A tree has a unique arborescence converging to any chosen root and using its edges. -/
theorem _root_.SimpleGraph.IsTree.existsUnique_isArborescence {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) :
    ∃! p : V → V, IsArborescence r p ∧ parentGraph r p = G := by
  obtain ⟨p, hp, hsub⟩ := exists_isArborescence_of_reflTransGen
    (fun v ↦ (SimpleGraph.reachable_iff_reflTransGen _ _).mp (hG.connected v r))
  have heq : parentGraph r p = G :=
    ((SimpleGraph.isTree_iff_maximal_isAcyclic.mp hp.isTree_parentGraph).2.eq_of_le
      hG.isAcyclic (hp.parentGraph_le_iff.2 hsub))
  refine ⟨p, ⟨hp, heq⟩, fun q ⟨hq, hqG⟩ ↦ ?_⟩
  exact hq.eq_of_parentGraph_le hp.apply_root (by rw [heq, hqG])

/-- Forgetting directions bijects arborescences rooted at `r` with undirected trees on `V`. -/
noncomputable def arborescenceEquivTree (r : V) :
    {p : V → V // IsArborescence r p} ≃ {G : SimpleGraph V // G.IsTree} :=
  Equiv.ofBijective (fun p ↦ ⟨parentGraph r p.val, p.property.isTree_parentGraph⟩) <| by
    constructor
    · intro p q h
      exact Subtype.ext (p.property.eq_of_parentGraph_le q.property.apply_root
        (le_of_eq (congrArg Subtype.val h)))
    · rintro ⟨G, hG⟩
      obtain ⟨p, ⟨hp, hpG⟩, _⟩ := hG.existsUnique_isArborescence r
      exact ⟨⟨p, hp⟩, Subtype.ext hpG⟩

/-- The tree assigned to an arborescence consists of its unordered parent edges. -/
@[simp]
theorem arborescenceEquivTree_apply (r : V) (p : {p : V → V // IsArborescence r p}) :
    (arborescenceEquivTree r p).val = parentGraph r p.val := (rfl)

/-- Orienting a tree towards its root recovers precisely the original undirected graph. -/
@[simp]
theorem parentGraph_arborescenceEquivTree_symm (r : V)
    (G : {G : SimpleGraph V // G.IsTree}) :
    parentGraph r ((arborescenceEquivTree r).symm G).val = G.val :=
  congrArg Subtype.val ((arborescenceEquivTree r).apply_symm_apply G)

section Finite

variable [Fintype V] [DecidableEq V]

open Classical in
/-- The finite form of the tree correspondence, using the edge-set representation of
spanning trees of the complete graph. -/
noncomputable def arborescenceEquivSpanningTree (r : V) :
    {p : V → V // IsArborescence r p} ≃
      {F : Finset (Sym2 V) // F ∈ (⊤ : SimpleGraph V).spanningTrees} :=
  Equiv.ofBijective (fun p ↦ ⟨(parentGraph r p.val).edgeFinset,
    p.property.isTree_parentGraph.edgeFinset_mem_spanningTrees le_top⟩) <| by
    constructor
    · intro p q h
      apply (arborescenceEquivTree r).injective
      exact Subtype.ext (SimpleGraph.edgeFinset_inj.mp (congrArg Subtype.val h))
    · rintro ⟨F, hF⟩
      obtain ⟨hsub, htree⟩ := SimpleGraph.mem_spanningTrees.mp hF
      refine ⟨(arborescenceEquivTree r).symm ⟨_, htree⟩, Subtype.ext ?_⟩
      dsimp only
      rw [parentGraph_arborescenceEquivTree_symm]
      apply Finset.coe_injective
      rw [SimpleGraph.coe_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet_of_subset]
      exact fun e he ↦ SimpleGraph.mem_edgeFinset.mp (hsub he)

open Classical in
/-- The spanning tree assigned to an arborescence is its set of unordered parent edges. -/
@[simp]
theorem arborescenceEquivSpanningTree_apply (r : V)
    (p : {p : V → V // IsArborescence r p}) :
    (arborescenceEquivSpanningTree r p).val = (parentGraph r p.val).edgeFinset := (rfl)

open Classical in
/-- Orienting a spanning tree towards its root recovers its edge set. -/
@[simp]
theorem edgeFinset_parentGraph_arborescenceEquivSpanningTree_symm (r : V)
    (F : {F : Finset (Sym2 V) // F ∈ (⊤ : SimpleGraph V).spanningTrees}) :
    (parentGraph r ((arborescenceEquivSpanningTree r).symm F).val).edgeFinset = F.val :=
  congrArg Subtype.val ((arborescenceEquivSpanningTree r).apply_symm_apply F)

/-- **Cayley's formula for arborescences.** On a finite vertex type with `n` elements, there are
`n ^ (n - 2)` spanning arborescences converging to any root: forgetting directions is a bijection
onto the trees on the vertex type. -/
@[simp]
theorem card_isArborescence (r : V) :
    Fintype.card {p : V → V // IsArborescence r p} = Fintype.card V ^ (Fintype.card V - 2) := by
  have : Nonempty V := ⟨r⟩
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (arborescenceEquivTree r),
    SimpleGraph.card_isTree, Nat.card_eq_fintype_card]

omit [DecidableEq V] in
/-- **Cayley's formula for spanning trees.** The complete graph on `n ≥ 1` vertices has
`n ^ (n - 2)` spanning trees. It has none when there are no vertices, as a tree is nonempty. -/
@[simp]
theorem _root_.SimpleGraph.numSpanningTrees_top [Nonempty V]
    [Fintype (⊤ : SimpleGraph V).edgeSet] :
    (⊤ : SimpleGraph V).numSpanningTrees = Fintype.card V ^ (Fintype.card V - 2) := by
  classical
  obtain ⟨r⟩ := ‹Nonempty V›
  rw [← card_isArborescence r, Fintype.card_congr (arborescenceEquivSpanningTree r),
    Fintype.card_coe, SimpleGraph.numSpanningTrees_def]
  congr!

/-- The edges of the parent graph of an arborescence are its unordered parent arcs. -/
theorem IsArborescence.edgeFinset_parentGraph [Fintype (parentGraph r p).edgeSet]
    (hp : IsArborescence r p) :
    (parentGraph r p).edgeFinset = (Finset.univ.erase r).image fun v ↦ s(v, p v) := by
  ext e
  rw [SimpleGraph.mem_edgeFinset, Finset.mem_image]
  constructor
  · intro he
    obtain ⟨v, hv⟩ := hp.parentEdgeEquiv.surjective ⟨e, he⟩
    exact ⟨v, by simp [v.property], by rw [← hp.parentEdgeEquiv_apply, hv]⟩
  · rintro ⟨v, hv, rfl⟩
    exact hp.adj_parentGraph (Finset.ne_of_mem_erase hv)

/-- **Spanning trees as arborescences.** Forgetting directions is a bijection from the
arborescences converging to `r` whose parent arcs are edges of `G` onto the spanning trees of
`G`. -/
theorem _root_.SimpleGraph.bijOn_image_spanningTrees (G : SimpleGraph V) [Fintype G.edgeSet]
    (r : V) :
    Set.BijOn (fun p : V → V ↦ (Finset.univ.erase r).image fun v ↦ s(v, p v))
      {p | IsArborescence r p ∧ ∀ v, v ≠ r → G.Adj v (p v)} G.spanningTrees := by
  classical
  refine ⟨fun p ⟨hp, hpG⟩ ↦ ?_, fun p ⟨hp, _⟩ q ⟨hq, _⟩ h ↦ ?_, fun F hF ↦ ?_⟩
  · simpa only [hp.edgeFinset_parentGraph, Finset.mem_coe] using
      hp.isTree_parentGraph.edgeFinset_mem_spanningTrees (hp.parentGraph_le_iff.2 hpG)
  · simp only [← hp.edgeFinset_parentGraph, ← hq.edgeFinset_parentGraph] at h
    exact hp.eq_of_parentGraph_le hq.apply_root (SimpleGraph.edgeFinset_inj.1 h).le
  · -- Orient `F` towards `r`, as a spanning tree of the complete graph.
    have hFG := (SimpleGraph.mem_spanningTrees.1 hF).1
    have hFtop : F ∈ (⊤ : SimpleGraph V).spanningTrees := SimpleGraph.spanningTrees_mono le_top hF
    obtain ⟨⟨p, hp⟩, hpF⟩ := (arborescenceEquivSpanningTree r).surjective ⟨F, hFtop⟩
    replace hpF : (parentGraph r p).edgeFinset = F := by simpa using congrArg Subtype.val hpF
    refine ⟨p, ⟨hp, hp.parentGraph_le_iff.1 ?_⟩, ?_⟩
    · rwa [← SimpleGraph.edgeFinset_subset_edgeFinset, hpF]
    · simpa only [hp.edgeFinset_parentGraph] using hpF

omit [Fintype V] [DecidableEq V] in
/-- Distinct vertices of an arborescence, other than the root, have distinct parent edges. -/
private theorem IsArborescence.eq_of_mk_apply_eq (hp : IsArborescence r p) {u v : V} (hu : u ≠ r)
    (hv : v ≠ r) (h : s(u, p u) = s(v, p v)) : u = v := by
  have he : hp.parentEdgeEquiv ⟨u, hu⟩ = hp.parentEdgeEquiv ⟨v, hv⟩ :=
    Subtype.ext (by simpa only [hp.parentEdgeEquiv_apply] using h)
  exact congrArg Subtype.val (hp.parentEdgeEquiv.injective he)

/-- In the tree of an arborescence, following parents from `p x` leads to the root without using the
parent edge of `x`. -/
private theorem IsArborescence.reachable_erase_apply (hp : IsArborescence r p) {x : V}
    (hx : x ≠ r) :
    (SimpleGraph.fromEdgeSet ((((Finset.univ.erase r).image fun v ↦ s(v, p v)).erase s(p x, x) :
      Finset (Sym2 V)) : Set (Sym2 V))).Reachable r (p x) := by
  obtain ⟨d, hd⟩ := Function.exists_height_of_forall_exists_iterate_eq hp.exists_iterate_eq
  -- All vertices of smaller height than `x` are joined to the root, by induction on the height.
  suffices h : ∀ n, ∀ v, d v = n → d v < d x → (SimpleGraph.fromEdgeSet
      ((((Finset.univ.erase r).image fun v ↦ s(v, p v)).erase s(p x, x) :
        Finset (Sym2 V)) : Set (Sym2 V))).Reachable r v from h _ _ rfl (hd x hx)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v hvn hlt
    by_cases hv : v = r
    · exact hv ▸ .rfl
    have hpv := hd v hv
    refine (ih (d (p v)) (by omega) _ rfl (by omega)).trans (SimpleGraph.Adj.reachable ?_)
    refine (SimpleGraph.fromEdgeSet_adj _).2 ⟨?_, (hp.ne_apply hv).symm⟩
    rw [Finset.mem_coe, Finset.mem_erase, Sym2.eq_swap (a := p v), Sym2.eq_swap (a := p x)]
    refine ⟨fun h ↦ hlt.ne (congrArg d (hp.eq_of_mk_apply_eq hv hx h)), ?_⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hv, Finset.mem_univ _⟩)

/-- **Moving the root of a tree, through parents.** Orient a tree towards a root `r`, and let `p` be
its parent function. Moving the root of the tree from `r` to `r'` by `SimpleGraph.treeStep` makes
`r'` the parent of `r` and removes the arc from `r'` to its parent; every other vertex keeps its
parent. -/
theorem IsArborescence.treeStep_image (hp : IsArborescence r p) (r' : V) :
    SimpleGraph.treeStep ((Finset.univ.erase r).image fun v ↦ s(v, p v)) r r' =
      (Finset.univ.erase r').image
        fun v ↦ s(v, Function.update (Function.update p r r') r' r' v) := by
  classical
  rcases eq_or_ne r' r with rfl | hr
  · have h : Function.update p r' r' = p := by simp [hp.apply_root]
    simp [h]
  have hT : ((Finset.univ.erase r).image fun v ↦ s(v, p v)) ∈
      (⊤ : SimpleGraph V).spanningTrees :=
    ((⊤ : SimpleGraph V).bijOn_image_spanningTrees r).mapsTo ⟨hp, fun _ hv ↦ hp.ne_apply hv⟩
  have hw : s(p r', r') ∈ (Finset.univ.erase r).image fun v ↦ s(v, p v) := by
    rw [Sym2.eq_swap]
    exact Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hr, Finset.mem_univ _⟩)
  rw [SimpleGraph.treeStep_eq_insert_erase hT hw (hp.reachable_erase_apply hr)]
  -- Compare the two edge sets vertex by vertex.
  ext e
  simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, and_true]
  constructor
  · rintro (rfl | ⟨hne, v, hv, rfl⟩)
    · exact ⟨r, hr.symm, by simp [hr.symm]⟩
    · have hv' : v ≠ r' := by
        rintro rfl
        exact hne Sym2.eq_swap
      exact ⟨v, hv', by simp [hv, hv']⟩
  · rintro ⟨v, hv', rfl⟩
    rcases eq_or_ne v r with rfl | hv
    · simp [hv']
    · refine .inr ⟨fun h ↦ hv' (hp.eq_of_mk_apply_eq hv hr ?_), v, hv, by simp [hv, hv']⟩
      simpa [hv, hv', Sym2.eq_swap (a := p r')] using h

open Finset in
/-- **Degrees in the parent graph.** A vertex of an arborescence is adjacent to its children,
the vertices `u ≠ r` with `p u = v`, and, unless it is the root, to its parent. -/
theorem IsArborescence.degree_parentGraph (hp : IsArborescence r p) (v : V)
    [Fintype ((parentGraph r p).neighborSet v)] :
    (parentGraph r p).degree v = #{u | u ≠ r ∧ p u = v} + if v = r then 0 else 1 := by
  have hnbr : (parentGraph r p).neighborFinset v =
      ({u | u ≠ r ∧ p u = v} : Finset V) ∪ if v = r then ∅ else {p v} := by
    ext u
    rw [SimpleGraph.mem_neighborFinset, parentGraph_adj, Finset.mem_union, Finset.mem_filter]
    split_ifs with hv
    · subst hv
      simp only [Finset.mem_univ, true_and, Finset.notMem_empty, or_false]
      refine ⟨?_, fun ⟨hu, hpu⟩ ↦ ⟨fun h ↦ hu h.symm, .inr ⟨hu, hpu⟩⟩⟩
      rintro ⟨_, ⟨h, _⟩ | h⟩
      · exact absurd rfl h
      · exact h
    · simp only [Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨_, ⟨_, h⟩ | h⟩
        · exact .inr h.symm
        · exact .inl h
      · rintro (⟨hu, hpu⟩ | rfl)
        · exact ⟨fun h ↦ hp.ne_apply hu (h ▸ hpu.symm), .inr ⟨hu, hpu⟩⟩
        · exact ⟨hp.ne_apply hv, .inl ⟨hv, rfl⟩⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr, Finset.card_union_of_disjoint]
  · split_ifs <;> simp
  · split_ifs with hv
    · exact Finset.disjoint_empty_right _
    · refine Finset.disjoint_singleton_right.mpr fun h ↦ ?_
      exact hp.apply_apply_ne hv (Finset.mem_filter.mp h).2.2

/-- The product of weights on the unordered edges of an arborescence's tree equals the
product on its parent arcs. -/
theorem IsArborescence.prod_edgeFinset_parentGraph {M : Type*} [CommMonoid M]
    [Fintype (parentGraph r p).edgeSet] (hp : IsArborescence r p) (w : Sym2 V → M) :
    ∏ e ∈ (parentGraph r p).edgeFinset, w e = ∏ v ∈ Finset.univ.erase r, w s(v, p v) := by
  classical
  calc
    _ = ∏ e : (parentGraph r p).edgeSet, w e.val :=
      Finset.prod_subtype _ (fun _ ↦ SimpleGraph.mem_edgeFinset) _
    _ = ∏ v : {v : V // v ≠ r}, w s(v.val, p v.val) :=
      (Fintype.prod_equiv hp.parentEdgeEquiv _ _ (by simp)).symm
    _ = _ := (Finset.prod_subtype (Finset.univ.erase r) (by simp) (fun v ↦ w s(v, p v))).symm

/-- Symmetric arc weights give the same product before and after forgetting directions. -/
theorem IsArborescence.prod_symmetric_parentGraph {M : Type*} [CommMonoid M]
    [Fintype (parentGraph r p).edgeSet] (hp : IsArborescence r p)
    (w : V → V → M) (hw : ∀ a b, w a b = w b a) :
    ∏ e ∈ (parentGraph r p).edgeFinset, Sym2.lift ⟨w, hw⟩ e =
      ∏ v ∈ Finset.univ.erase r, w v (p v) := by
  rw [hp.prod_edgeFinset_parentGraph]
  simp

end Finite

/-- In the tree of an arborescence, the number of children of `v` is the number of vertices `u ≠ r`
with parent `v`. -/
theorem IsArborescence.childCount_parentGraph (hp : IsArborescence r p) (v : V) :
    (parentGraph r p).childCount r v = Nat.card {u : V // u ≠ r ∧ p u = v} := by
  rw [SimpleGraph.childCount_def, ← Set.coe_ofPred, Nat.card_coe_set_eq]
  congr 1
  ext u
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hadj, hlt⟩
    rcases (parentGraph_adj.1 hadj).2 with ⟨hv, rfl⟩ | h
    · have := hp.dist_parentGraph_eq_add_one hv
      omega
    · exact h
  · rintro ⟨hu, rfl⟩
    exact ⟨(hp.adj_parentGraph hu).symm, by rw [hp.dist_parentGraph_eq_add_one hu]; omega⟩

section Option

/-! ### Rooted forests as spanning trees on `Option V`

By `TauCeti.bijOn_bind_isArborescence_none`, the rooted forests on `V`, as parent functions
`p : V → Option V`, are the arborescences `o ↦ o.bind p` on `Option V` converging to `none`.
Adjoining `none` as the parent of all the roots makes such a forest a tree on `Option V`. -/

variable [Fintype V] [DecidableEq V] (H : SimpleGraph (Option V)) [Fintype H.edgeSet]

/-- **Spanning trees as parent functions.** Joining every vertex `v` to its parent `p v`, or to
`none` if it is a root, is a bijection from the rooted forests `p : V → Option V` whose arcs
`v → p v` are edges of `H` onto the spanning trees of the graph `H` on `Option V`. -/
theorem _root_.SimpleGraph.bijOn_image_some_spanningTrees :
    Set.BijOn (fun p : V → Option V ↦ Finset.univ.image fun v ↦ s(some v, p v))
      {p | IsArborescence none (fun o : Option V ↦ o.bind p) ∧ ∀ v, H.Adj (some v) (p v)}
      H.spanningTrees := by
  have himage (p : V → Option V) : ((Finset.univ.erase none).image fun o ↦ s(o, o.bind p)) =
      Finset.univ.image fun v ↦ s(some v, p v) := by
    ext e
    simp [Option.exists]
  have h := (H.bijOn_image_spanningTrees none).comp
    (bijOn_bind_isArborescence_none.subset_right fun _ hq ↦ hq.1)
  simp only [Function.comp_def, himage] at h
  convert h using 1
  ext p
  simp +contextual [Option.forall]

/-- **Spanning trees by the neighbours of a vertex, as parent functions.** Joining every vertex `v`
to its parent `p v`, or to `none` if it is a root, is a bijection from the rooted forests
`p : V → Option V` with set of roots `R` whose arcs `v → p v` are edges of `H` onto the spanning
trees of the graph `H` on `Option V` in which the neighbours of `none` are exactly the vertices of
`R`. -/
theorem _root_.SimpleGraph.bijOn_image_some_spanningTrees_neighbors_none (R : Finset V) :
    Set.BijOn (fun p : V → Option V ↦ Finset.univ.image fun v ↦ s(some v, p v))
      {p | (IsArborescence none (fun o : Option V ↦ o.bind p) ∧ ∀ v, H.Adj (some v) (p v)) ∧
        ∀ v, p v = none ↔ v ∈ R}
      {T | T ∈ H.spanningTrees ∧ ∀ v, s(none, some v) ∈ T ↔ v ∈ R} := by
  convert H.bijOn_image_some_spanningTrees.subset_right
    (r := {T | T ∈ H.spanningTrees ∧ ∀ v, s(none, some v) ∈ T ↔ v ∈ R}) fun _ hT ↦ hT.1 using 1
  ext p
  have hnone (v : V) :
      s(none, some v) ∈ (Finset.univ.image fun v ↦ s(some v, p v)) ↔ p v = none := by
    simp
  exact and_congr_right fun hp ↦
    ⟨fun h ↦ ⟨H.bijOn_image_some_spanningTrees.mapsTo hp, fun v ↦ (hnone v).trans (h v)⟩,
      fun h v ↦ (hnone v).symm.trans (h.2 v)⟩

/-- **Rooted forests as trees with one more vertex.** Joining every vertex `v` to its parent `p v`,
or to `none` if it is a root, is a bijection from the rooted forests `p : V → Option V` with set of
roots `R` onto the trees on `Option V` in which the neighbours of `none` are exactly the vertices of
`R`. -/
theorem bijOn_image_some_spanningTrees_top_neighbors_none
    [Fintype (⊤ : SimpleGraph (Option V)).edgeSet] (R : Finset V) :
    Set.BijOn (fun p : V → Option V ↦ Finset.univ.image fun v ↦ s(some v, p v))
      {p | IsArborescence none (fun o : Option V ↦ o.bind p) ∧ ∀ v, p v = none ↔ v ∈ R}
      {T | T ∈ (⊤ : SimpleGraph (Option V)).spanningTrees ∧ ∀ v, s(none, some v) ∈ T ↔ v ∈ R} := by
  convert (⊤ : SimpleGraph (Option V)).bijOn_image_some_spanningTrees_neighbors_none R using 1
  ext p
  refine and_congr_left' (iff_self_and.2 fun hp v ↦ ?_)
  exact (SimpleGraph.top_adj _ _).2 (hp.ne_apply (Option.some_ne_none v))

end Option

end TauCeti
