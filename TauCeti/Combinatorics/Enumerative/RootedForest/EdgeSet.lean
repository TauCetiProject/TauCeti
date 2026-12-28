/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.RootedForest.Basic
public import TauCeti.Combinatorics.SimpleGraph.RootedForest
import TauCeti.Combinatorics.SimpleGraph.Arborescence

/-!
# Rooted forests and their edge sets

A rooted forest on a finite vertex type `V`, given by its parent function `p : V → Option V`, has
two sets of undirected edges. The first, `TauCeti.forestEdges p`, consists of the edges `{v, u}`
of `V` with `p v = some u`. The second, `TauCeti.treeEdges p`, consists of the edges `{v, p v}` of
`Option V`, for all `v`: here `none` is one further vertex, joined to all the roots. A rooted forest
is determined by `treeEdges p`, and by `forestEdges p` together with its set of roots. This file
proves this and identifies the edge sets that occur:

* `treeEdges` is a bijection from the rooted forests with set of roots `R` onto the trees on
  `Option V` in which the neighbours of `none` are exactly the vertices of `R`;
* `forestEdges` is a bijection from the rooted forests with set of roots `R` onto the edge sets in
  `SimpleGraph.rootedForests` for the complete graph on `V`, those of the acyclic graphs with
  exactly one vertex of `R` in every component. The parent of a vertex `v` that is not in `R` is
  the next vertex on the path from `v` to `R`.

So the counts of rooted forests as parent functions and as edge sets agree. Both bijections restrict
to the rooted forests whose edges lie in a given graph.

## Main definitions

* `TauCeti.treeEdges p`: the edges `{v, p v}` on `Option V`.
* `TauCeti.forestEdges p`: the edges `{v, u}` on `V` with `p v = some u`.

## Main results

* `SimpleGraph.bijOn_treeEdges_spanningTrees`: the rooted forests on `V` whose arcs `v → p v` are
  edges of a graph `H` on `Option V` correspond to the spanning trees of `H`;
  `SimpleGraph.bijOn_treeEdges_spanningTrees_neighbors_none` is the version with a given set of
  roots.
* `TauCeti.bijOn_treeEdges_spanningTrees_top`, `Finset.bijOn_treeEdges`: the same for all rooted
  forests on `V`, and for those with set of roots `R`, with the complete graph on `Option V`.
* `Finset.bijOn_forestEdges`: the rooted forests with set of roots `R` correspond to the forests
  of the complete graph rooted at `R`; `SimpleGraph.bijOn_forestEdges_rootedForests` is the version
  for the forests of an arbitrary graph on `V`.
* `TauCeti.apply_eq_some_snd_of_isPath`: the parent of `v` is the next vertex on a path from `v` to
  a root.
* `Finset.card_isRootedForest_rootSet_eq_card_rootedForests`,
  `SimpleGraph.card_isRootedForest_adj_eq_card_rootedForests`: the resulting equalities of numbers.
* `TauCeti.IsRootedForest.card_treeEdges`,
  `TauCeti.IsRootedForest.card_forestEdges_add_card_rootSet`: the numbers of edges.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, Cambridge University Press, 1999, §5.3,
  pp. 23–25, where rooted forests are called planted forests.
* C. Defant, *EnumerativeCombinatorics* (AxiomMath, Apache-2.0),
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, file
  `EnumerativeCombinatorics/Tree/PlantedForestGraph.lean`: the theorem `bijOn_toGraph_roots` there
  identifies rooted forests with pairs of an acyclic graph on `V` and a set containing one vertex of
  each component. The proofs here go through the trees on `Option V` instead.
-/

public section

open Finset

namespace TauCeti

variable {V : Type*} [Fintype V] [DecidableEq V] {p : V → Option V}

/-! ### The two edge sets -/

/-- The edges `{v, p v}` on `Option V`, for all vertices `v` of a parent function `p`. For a rooted
forest they form a tree, in which `none` is joined to all the roots. -/
def treeEdges (p : V → Option V) : Finset (Sym2 (Option V)) :=
  univ.image fun v ↦ s(some v, p v)

/-- The edges `{v, u}` on `V` with `p v = some u`, joining the vertices of a parent function `p` to
their parents. -/
def forestEdges (p : V → Option V) : Finset (Sym2 V) :=
  {e | ∃ v u, p v = some u ∧ s(v, u) = e}

/-- The definition of `treeEdges`, as an image. -/
theorem treeEdges_def (p : V → Option V) : treeEdges p = univ.image fun v ↦ s(some v, p v) :=
  (rfl)

/-- The edges of `treeEdges p` are the pairs `{v, p v}`. -/
theorem mem_treeEdges {e : Sym2 (Option V)} : e ∈ treeEdges p ↔ ∃ v, s(some v, p v) = e := by
  simp [treeEdges]

/-- The vertex `none` is not joined to itself. -/
@[simp]
theorem mk_none_none_notMem_treeEdges : s(none, none) ∉ treeEdges p := by
  simp [mem_treeEdges]

/-- The neighbours of `none` are the roots. -/
@[simp]
theorem mk_none_some_mem_treeEdges {v : V} : s(none, some v) ∈ treeEdges p ↔ p v = none := by
  simp [mem_treeEdges]

/-- The neighbours of `none` are the roots. -/
@[simp]
theorem mk_some_none_mem_treeEdges {v : V} : s(some v, none) ∈ treeEdges p ↔ p v = none := by
  rw [Sym2.eq_swap, mk_none_some_mem_treeEdges]

/-- Two vertices of `V` are joined when one is the parent of the other. -/
@[simp]
theorem mk_some_some_mem_treeEdges {u v : V} :
    s(some u, some v) ∈ treeEdges p ↔ p u = some v ∨ p v = some u := by
  simp only [mem_treeEdges, Sym2.eq_iff, Option.some_inj]
  grind

/-- The definition of `forestEdges`, as a filter. -/
theorem forestEdges_def (p : V → Option V) :
    forestEdges p = ({e | ∃ v u, p v = some u ∧ s(v, u) = e} : Finset (Sym2 V)) :=
  (rfl)

/-- The edges of `forestEdges p` are the pairs of a vertex and its parent. -/
theorem mem_forestEdges {e : Sym2 V} :
    e ∈ forestEdges p ↔ ∃ v u, p v = some u ∧ s(v, u) = e := by
  simp [forestEdges]

/-- Two vertices are joined when one is the parent of the other. -/
@[simp]
theorem mk_mem_forestEdges {u v : V} :
    s(u, v) ∈ forestEdges p ↔ p u = some v ∨ p v = some u := by
  simp only [mem_forestEdges, Sym2.eq_iff]
  grind

/-- There are no edges exactly when no vertex has a parent. -/
@[simp]
theorem forestEdges_eq_empty_iff : forestEdges p = ∅ ↔ p = fun _ ↦ none := by
  simp only [eq_empty_iff_forall_notMem, mem_forestEdges, funext_iff,
    Option.eq_none_iff_forall_ne_some]
  grind

/-- Deleting the vertex `none` and its edges from `treeEdges p` leaves `forestEdges p`. -/
@[simp]
theorem preimage_some_treeEdges (p : V → Option V) :
    (treeEdges p).preimage (Sym2.map some) (Sym2.map.injective (Option.some_injective V)).injOn =
      forestEdges p := by
  ext e
  induction e using Sym2.ind
  simp

/-- The edges of `treeEdges p` are edges of a graph `H` on `Option V` exactly when every vertex `v`
is adjacent in `H` to `p v`. -/
theorem treeEdges_subset_edgeFinset_iff {H : SimpleGraph (Option V)} [Fintype H.edgeSet] :
    treeEdges p ⊆ H.edgeFinset ↔ ∀ v, H.Adj (some v) (p v) := by
  simp [treeEdges_def, image_subset_iff]

/-- The edges of `forestEdges p` are edges of a graph `G` exactly when every vertex that is not a
root is adjacent in `G` to its parent. -/
theorem forestEdges_subset_edgeFinset_iff {G : SimpleGraph V} [Fintype G.edgeSet] :
    forestEdges p ⊆ G.edgeFinset ↔ ∀ v u, p v = some u → G.Adj v u := by
  refine ⟨fun h v u hv ↦ by simpa using h (mk_mem_forestEdges.2 (.inl hv)), fun h e he ↦ ?_⟩
  obtain ⟨v, u, hv, rfl⟩ := mem_forestEdges.1 he
  simpa using h v u hv

/-! ### Rooted forests on `V` as trees on `Option V` -/

section Tree

variable (H : SimpleGraph (Option V)) [Fintype H.edgeSet]

/-- **Spanning trees as parent functions.** Joining every vertex `v` to its parent `p v`, or to
`none` if it is a root, is a bijection from the rooted forests `p : V → Option V` whose arcs
`v → p v` are edges of `H` onto the spanning trees of the graph `H` on `Option V`. -/
theorem _root_.SimpleGraph.bijOn_treeEdges_spanningTrees :
    Set.BijOn treeEdges {p : V → Option V | IsRootedForest p ∧ ∀ v, H.Adj (some v) (p v)}
      H.spanningTrees := by
  have himage (p : V → Option V) :
      ((univ.erase none).image fun o ↦ s(o, o.bind p)) = treeEdges p := by
    ext e
    simp [mem_treeEdges, Option.exists]
  have h := (H.bijOn_image_spanningTrees none).comp
    (bijOn_bind_isArborescence_none.subset_right fun _ hq ↦ hq.1)
  simp only [Function.comp_def, himage] at h
  convert h using 1
  ext p
  simp +contextual [isRootedForest_def, Option.forall]

/-- **Spanning trees by the neighbours of a vertex, as parent functions.** Joining every vertex `v`
to its parent `p v`, or to `none` if it is a root, is a bijection from the rooted forests
`p : V → Option V` with set of roots `R` whose arcs `v → p v` are edges of `H` onto the spanning
trees of the graph `H` on `Option V` in which the neighbours of `none` are exactly the vertices of
`R`. -/
theorem _root_.SimpleGraph.bijOn_treeEdges_spanningTrees_neighbors_none (R : Finset V) :
    Set.BijOn treeEdges
      {p : V → Option V | IsRootedForest p ∧ rootSet p = R ∧ ∀ v, H.Adj (some v) (p v)}
      {T | T ∈ H.spanningTrees ∧ ∀ v, s(none, some v) ∈ T ↔ v ∈ R} := by
  have hroot (p : V → Option V) :
      (∀ v, s(none, some v) ∈ treeEdges p ↔ v ∈ R) ↔ rootSet p = R := by
    simp [Finset.ext_iff]
  convert H.bijOn_treeEdges_spanningTrees.inter_mapsTo (s₂ := {p | rootSet p = R})
    (t₂ := {T | ∀ v, s(none, some v) ∈ T ↔ v ∈ R}) (fun p ↦ (hroot p).2)
    (fun p hp ↦ (hroot p).1 hp.2) using 1
  · ext p
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    tauto
  · ext T
    simp

end Tree

section TreeTop

variable [Fintype (⊤ : SimpleGraph (Option V)).edgeSet]

/-- **Rooted forests as trees with one more vertex.** Joining every vertex `v` to its parent `p v`,
or to `none` if it is a root, is a bijection from the rooted forests on `V` onto the trees on
`Option V`. -/
theorem bijOn_treeEdges_spanningTrees_top :
    Set.BijOn treeEdges {p : V → Option V | IsRootedForest p}
      (⊤ : SimpleGraph (Option V)).spanningTrees := by
  convert (⊤ : SimpleGraph (Option V)).bijOn_treeEdges_spanningTrees using 1
  ext p
  simpa using IsRootedForest.some_ne_apply

/-- **Rooted forests with given roots as trees with one more vertex.** Joining every vertex `v` to
its parent `p v`, or to `none` if it is a root, is a bijection from the rooted forests with set of
roots `R` onto the trees on `Option V` in which the neighbours of `none` are exactly the vertices of
`R`. -/
theorem _root_.Finset.bijOn_treeEdges (R : Finset V) :
    Set.BijOn treeEdges {p : V → Option V | IsRootedForest p ∧ rootSet p = R}
      {T | T ∈ (⊤ : SimpleGraph (Option V)).spanningTrees ∧ ∀ v, s(none, some v) ∈ T ↔ v ∈ R} := by
  convert (⊤ : SimpleGraph (Option V)).bijOn_treeEdges_spanningTrees_neighbors_none R using 1
  ext p
  simpa using fun hp _ ↦ hp.some_ne_apply

end TreeTop

/-- The tree of a rooted forest on `n` vertices has `n` edges, one for each vertex. -/
theorem IsRootedForest.card_treeEdges (hp : IsRootedForest p) :
    #(treeEdges p) = Fintype.card V := by
  have h := SimpleGraph.card_add_one_of_mem_spanningTrees
    (bijOn_treeEdges_spanningTrees_top.mapsTo hp)
  simpa using h

/-! ### Rooted forests on `V` as forests of a graph on `V` -/

/-- **Rooted forests as edge sets.** Joining every vertex that is not a root to its parent is a
bijection from the rooted forests with set of roots `R` onto the forests of the complete graph
rooted at `R`. -/
theorem _root_.Finset.bijOn_forestEdges [Fintype (⊤ : SimpleGraph V).edgeSet] (R : Finset V) :
    Set.BijOn forestEdges {p : V → Option V | IsRootedForest p ∧ rootSet p = R}
      ((⊤ : SimpleGraph V).rootedForests R : Set (Finset (Sym2 V))) :=
  ((SimpleGraph.bijOn_preimage_some_rootedForests_top R).comp R.bijOn_treeEdges).congr
    fun p _ ↦ preimage_some_treeEdges p

/-- **Rooted forests of a graph as edge sets.** Joining every vertex that is not a root to its
parent is a bijection from the rooted forests with set of roots `R` in which every other vertex is
adjacent in `G` to its parent onto the forests of `G` rooted at `R`. -/
theorem _root_.SimpleGraph.bijOn_forestEdges_rootedForests (G : SimpleGraph V) [Fintype G.edgeSet]
    (R : Finset V) :
    Set.BijOn forestEdges
      {p : V → Option V | IsRootedForest p ∧ rootSet p = R ∧ ∀ v u, p v = some u → G.Adj v u}
      (G.rootedForests R : Set (Finset (Sym2 V))) := by
  convert R.bijOn_forestEdges.inter_mapsTo
    (s₂ := {p | ∀ v u, p v = some u → G.Adj v u}) (t₂ := {F | F ⊆ G.edgeFinset})
    (fun p ↦ forestEdges_subset_edgeFinset_iff.2)
    (fun p hp ↦ forestEdges_subset_edgeFinset_iff.1 hp.2) using 1
  · ext p
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, and_assoc]
  · ext F
    have htop : G.edgeFinset ⊆ (⊤ : SimpleGraph V).edgeFinset :=
      SimpleGraph.edgeFinset_subset_edgeFinset.2 le_top
    simp only [SimpleGraph.mem_rootedForests, mem_coe, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨⟨h.1.trans htop, h.2⟩, h.1⟩, fun h ↦ ⟨h.2, h.1.2⟩⟩

/-- **The parent is the next vertex on the way to a root.** In the graph on `V` obtained from
`forestEdges p` by discarding loops, the second vertex of any path from a vertex `v` that is not a
root to a root is the parent of `v`. This holds for every function `p : V → Option V`, rooted forest
or not; there are loops to discard only if some vertex is its own parent, so none for a rooted
forest. -/
theorem apply_eq_some_snd_of_isPath {v r : V} (hv : v ∉ rootSet p) (hr : r ∈ rootSet p)
    {w : (SimpleGraph.fromEdgeSet (forestEdges p : Set (Sym2 V))).Walk v r} (hw : w.IsPath) :
    p v = some w.snd := by
  rw [mem_rootSet] at hv hr
  induction w with
  | nil => exact absurd hr hv
  | @cons v u _ h w ih =>
    rw [SimpleGraph.Walk.cons_isPath_iff] at hw
    rw [SimpleGraph.Walk.snd_cons]
    have hu : p v = some u ∨ p u = some v := by
      simpa using ((SimpleGraph.fromEdgeSet_adj _).mp h).1
    -- If `v` were the parent of `u`, then `v` would be the next vertex after `u` on the path.
    refine hu.resolve_right fun hu ↦ hw.2 ?_
    rw [Option.some.inj (hu.symm.trans (ih (by simp [hu]) hr hw.1))]
    exact w.getVert_mem_support 1

/-- There are as many rooted forests with set of roots `R`, as parent functions, in which every
other vertex is adjacent in `G` to its parent, as forests of `G` rooted at `R`, as edge sets. -/
theorem _root_.SimpleGraph.card_isRootedForest_adj_eq_card_rootedForests (G : SimpleGraph V)
    [DecidableRel G.Adj] [Fintype G.edgeSet] (R : Finset V) :
    #{p : V → Option V | IsRootedForest p ∧ rootSet p = R ∧ ∀ v u, p v = some u → G.Adj v u} =
      #(G.rootedForests R) :=
  Set.BijOn.finsetCard_eq forestEdges (by simpa using G.bijOn_forestEdges_rootedForests R)

/-- There are as many rooted forests with set of roots `R`, as parent functions, as forests of the
complete graph rooted at `R`, as edge sets. -/
theorem _root_.Finset.card_isRootedForest_rootSet_eq_card_rootedForests
    [Fintype (⊤ : SimpleGraph V).edgeSet] (R : Finset V) :
    #{p : V → Option V | IsRootedForest p ∧ rootSet p = R} =
      #((⊤ : SimpleGraph V).rootedForests R) :=
  Set.BijOn.finsetCard_eq forestEdges (by simpa using R.bijOn_forestEdges)

/-- A rooted forest with `k` roots on `n` vertices has `n - k` edges, one for each vertex that is
not a root. -/
theorem IsRootedForest.card_forestEdges_add_card_rootSet (hp : IsRootedForest p) :
    #(forestEdges p) + #(rootSet p) = Fintype.card V :=
  SimpleGraph.card_add_card_of_mem_rootedForests ((rootSet p).bijOn_forestEdges.mapsTo ⟨hp, rfl⟩)

end TauCeti
