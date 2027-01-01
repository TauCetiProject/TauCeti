/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Contract
public import TauCeti.Combinatorics.SimpleGraph.Minor.Basic
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Subgraph
import TauCeti.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Minors by deletions and contractions

A graph `K` is a *step minor* of `G`, written `G.IsStepMinor K`, when it arises from `G` by
finitely many steps, each of which deletes an edge, deletes an isolated vertex or contracts an
edge. This file proves that on a finite vertex type the minors of `G`, defined by branch sets, are
the graphs isomorphic to a step minor of `G`.

Every step minor of `G`, finite or not, is a minor of `G`: deletions give subgraphs, and the branch
sets of a contraction are the fibres of the collapsing map. For the converse, an edge inside a
branch set is contracted, which carries the minor model to the contraction; when no branch set
contains an edge, the minor is a subgraph, and is reached by deletions alone. The converse fails
for infinite graphs. The edgeless spanning subgraph of an infinite complete graph is a minor,
but after finitely many steps the untouched vertices still form an infinite clique.

## Main definitions

* `SimpleGraph.IsStepMinor G K`: `K` arises from `G` by finitely many deletions of an edge,
  deletions of an isolated vertex and contractions of an edge.
* `SimpleGraph.MinorModel.contract`: the minor model induced on the contraction of two distinct
  vertices in one branch set.
* `SimpleGraph.MinorModel.ofContract`: the minor model of the contraction of an edge of `G` in `G`.

## Main statements

* `SimpleGraph.IsStepMinor.trans`: being a step minor is transitive.
* `SimpleGraph.IsStepMinor.isMinor`: a step minor is a minor.
* `SimpleGraph.isStepMinor_of_le`: a spanning subgraph obtained by removing finitely many edges
  is a step minor.
* `SimpleGraph.isStepMinor_induce_compl_singleton`: deleting a vertex with finitely many incident
  edges gives a step minor.
* `SimpleGraph.IsContained.exists_isStepMinor`: a graph contained in a finite graph `G` is
  isomorphic to a step minor of `G`.
* `SimpleGraph.isMinor_iff_exists_isStepMinor`: for finite `G`, a graph is a minor of `G` if and
  only if it is isomorphic to a step minor of `G`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2012, Section 7.2.
-/

public section

namespace SimpleGraph

universe u

variable {V : Type u} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {u v : V}

/-! ### Step minors -/

/-- `G.IsStepMinor K` says that `K` arises from `G` by finitely many steps, each of which deletes
an edge, deletes an isolated vertex or contracts an edge. -/
inductive IsStepMinor (G : SimpleGraph V) : ∀ {U : Type u}, SimpleGraph U → Prop
  /-- No step: `G` arises from itself. -/
  | refl : IsStepMinor G G
  /-- Delete an edge. -/
  | deleteEdge {U : Type u} {K : SimpleGraph U} (h : IsStepMinor G K) {e : Sym2 U}
      (he : e ∈ K.edgeSet) : IsStepMinor G (K.deleteEdges {e})
  /-- Delete an isolated vertex. -/
  | deleteIsolated {U : Type u} {K : SimpleGraph U} (h : IsStepMinor G K) {x : U}
      (hx : K.IsIsolated x) : IsStepMinor G (K.induce {x}ᶜ)
  /-- Contract an edge. -/
  | contract {U : Type u} {K : SimpleGraph U} (h : IsStepMinor G K) {x y : U}
      (hxy : K.Adj x y) : IsStepMinor G (K.contract x y)

/-- **Transitivity**: a step minor of a step minor of `G` is a step minor of `G`. -/
theorem IsStepMinor.trans {U T : Type u} {K : SimpleGraph U} {L : SimpleGraph T}
    (h₁ : G.IsStepMinor K) (h₂ : K.IsStepMinor L) : G.IsStepMinor L := by
  induction h₂ with
  | refl => exact h₁
  | deleteEdge _ he ih => exact ih.deleteEdge he
  | deleteIsolated _ hx ih => exact ih.deleteIsolated hx
  | contract _ hxy ih => exact ih.contract hxy

/-- Deleting finitely many edges gives a step minor. -/
theorem isStepMinor_deleteEdges {s : Set (Sym2 V)} (hs : s.Finite) :
    G.IsStepMinor (G.deleteEdges s) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simpa only [deleteEdges_empty] using IsStepMinor.refl
  | @insert e s _ _ ih =>
    rw [← Set.union_singleton, ← deleteEdges_deleteEdges]
    by_cases he : e ∈ (G.deleteEdges s).edgeSet
    · exact ih.deleteEdge he
    · rwa [deleteEdges_eq_self.2 (Set.disjoint_singleton_right.2 he)]

/-- A graph obtained by removing finitely many edges is a step minor. -/
theorem isStepMinor_of_le {K : SimpleGraph V} (h : K ≤ G) (hfin : (G.edgeSet \ K.edgeSet).Finite) :
    G.IsStepMinor K := by
  simpa only [deleteEdges_sdiff_eq_of_le h] using isStepMinor_deleteEdges (G := G) hfin

/-- Deleting a vertex with finitely many incident edges gives a step minor. -/
theorem isStepMinor_induce_compl_singleton (hv : (G.incidenceSet v).Finite) :
    G.IsStepMinor (G.induce {v}ᶜ) := by
  rw [← induce_deleteIncidenceSet_of_notMem G (Set.notMem_compl_iff.2 rfl)]
  exact (isStepMinor_deleteEdges (G := G) hv).deleteIsolated
    (G.isIsolated_deleteIncidenceSet_self v)

/-! ### A step gives a minor model -/

/-- The minor model in `G` of the contraction of an edge `uv` of `G`: the branch set of the merged
vertex is `{u, v}`, and that of every other vertex is a singleton. -/
noncomputable def MinorModel.ofContract (huv : G.Adj u v) : G.MinorModel (G.contract u v) where
  branch x := collapse huv.ne ⁻¹' {x}
  pairwise_disjoint _ _ h := (Set.disjoint_singleton.2 h).preimage _
  connected x := by
    by_cases hx : (x : V) = u
    · have h : collapse huv.ne ⁻¹' {x} = {u, v} := by
        ext y
        simp [collapse_eq_iff, hx]
      rw [h]
      exact induce_pair_connected_of_adj huv
    · have h : collapse huv.ne ⁻¹' {x} = {(x : V)} := by
        ext y
        simp [collapse_eq_iff, hx]
      rw [h, induce_singleton_eq_top]
      exact connected_top
  exists_adj x y hxy := by
    have hself (z : {z // z ≠ v}) : collapse huv.ne (z : V) = z := collapse_of_ne _ z.property
    have hmerge {z : {z // z ≠ v}} (hz : (z : V) = u) : collapse huv.ne v = z :=
      (collapse_eq_iff _).2 (.inr ⟨hz, rfl⟩)
    rcases contract_adj.1 hxy with ⟨-, h | ⟨hx, h⟩ | ⟨hy, h⟩⟩
    exacts [⟨x, hself x, y, hself y, h⟩, ⟨v, hmerge hx, y, hself y, h⟩,
      ⟨x, hself x, v, hmerge hy, h.symm⟩]

/-- The branch sets of the contraction of an edge are the fibres of the collapsing map. -/
@[simp]
theorem MinorModel.ofContract_branch (huv : G.Adj u v) (x : {x // x ≠ v}) :
    (MinorModel.ofContract huv).branch x = collapse huv.ne ⁻¹' {x} :=
  (rfl)

/-- A graph that arises from `G` by deletions of edges, deletions of isolated vertices and
contractions of edges is a minor of `G`. -/
theorem IsStepMinor.isMinor {U : Type u} {K : SimpleGraph U} (h : G.IsStepMinor K) :
    G.IsMinor K := by
  induction h with
  | refl => exact .refl G
  | deleteEdge _ _ ih =>
    exact ih.trans (.of_injective (.ofLE (deleteEdges_le _)) Function.injective_id)
  | deleteIsolated _ _ ih => exact ih.trans (IsContained.isMinor ⟨(Embedding.induce _).toCopy⟩)
  | contract _ hxy ih => exact ih.trans (MinorModel.ofContract hxy).isMinor

/-! ### A minor is reached by steps -/

/-- If `u` and `v` lie in one branch set, then the collapsing map identifies no vertices of
different branch sets. -/
private theorem MinorModel.eq_of_collapse_eq (M : G.MinorModel H) {w a b : W}
    (hu : u ∈ M.branch w) (hv : v ∈ M.branch w) (huv : u ≠ v) {x y : V} (hx : x ∈ M.branch a)
    (hy : y ∈ M.branch b) (hxy : collapse huv x = collapse huv y) : a = b := by
  rcases (collapse_eq_collapse_iff huv).1 hxy with rfl | h
  · exact M.eq_of_mem_branch hx hy
  · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [(M.eq_of_mem_branch hx hu).trans (M.eq_of_mem_branch hv hy),
      (M.eq_of_mem_branch hx hv).trans (M.eq_of_mem_branch hu hy)]

/-- If distinct vertices `u` and `v` lie in one branch set of a minor model of `H` in `G`, then
`H` has a minor model in `G.contract u v` whose branch sets are the images of those in `G`. -/
noncomputable def MinorModel.contract (M : G.MinorModel H) {w : W} (hu : u ∈ M.branch w)
    (hv : v ∈ M.branch w) (huv : u ≠ v) : (G.contract u v).MinorModel H where
  branch w' := collapse huv '' M.branch w'
  pairwise_disjoint a b hab := by
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    exact hab (M.eq_of_collapse_eq hu hv huv hx hy hxy.symm)
  connected w' := (M.connected w').induce_image fun x _ y _ hxy ↦ by
    by_cases h : s(x, y) = s(u, v)
    exacts [.inl ((collapse_eq_collapse_iff huv).2 (.inr h)), .inr (hxy.contract_collapse huv h)]
  exists_adj a b hab := by
    obtain ⟨x, hx, y, hy, hxy⟩ := M.exists_adj a b hab
    refine ⟨_, Set.mem_image_of_mem _ hx, _, Set.mem_image_of_mem _ hy,
      hxy.contract_collapse huv fun h ↦ hab.ne ?_⟩
    exact M.eq_of_collapse_eq hu hv huv hx hy ((collapse_eq_collapse_iff huv).2 (.inr h))

/-- The branch sets in the contraction are the images of the branch sets in `G`. -/
@[simp]
theorem MinorModel.contract_branch (M : G.MinorModel H) {w : W} (hu : u ∈ M.branch w)
    (hv : v ∈ M.branch w) (huv : u ≠ v) (w' : W) :
    (M.contract hu hv huv).branch w' = collapse huv '' M.branch w' :=
  (rfl)

/-- A graph contained in a finite graph `G` is isomorphic to a step minor of `G`. -/
theorem IsContained.exists_isStepMinor [Finite V] (h : H ⊑ G) :
    ∃ (U : Type u) (K : SimpleGraph U), G.IsStepMinor K ∧ Nonempty (K ≃g H) := by
  induction hn : Nat.card V using Nat.strong_induction_on generalizing V with
  | _ n ih =>
    subst hn
    obtain ⟨f⟩ := h
    by_cases hf : Function.Surjective f
    · -- all vertices are used: delete the edges that do not come from `H`
      let e : W ≃ V := .ofBijective f ⟨f.injective, hf⟩
      exact ⟨V, H.map e.toEmbedding,
        isStepMinor_of_le (map_le_iff_le_comap ..|>.2 fun _ _ h ↦ f.toHom.map_adj h)
          (Set.toFinite _), ⟨(Iso.map e H).symm⟩⟩
    · -- otherwise delete an unused vertex
      simp only [Function.Surjective, not_forall, not_exists] at hf
      obtain ⟨v, hv⟩ := hf
      obtain ⟨U, K, hK, hKH⟩ := ih _ (Finite.card_subtype_lt (x := v) (by simp))
        (V := ({v}ᶜ : Set V)) (G := G.induce {v}ᶜ)
        ⟨⟨⟨fun w ↦ ⟨f w, Set.mem_compl_singleton_iff.2 (hv w)⟩,
          fun h ↦ induce_adj.2 (f.toHom.map_adj h)⟩,
          fun a b hab ↦ f.injective (congrArg Subtype.val hab)⟩⟩ rfl
      exact ⟨U, K, (isStepMinor_induce_compl_singleton (Set.toFinite _)).trans hK, hKH⟩

/-- **Minors in steps**: the minors of a finite graph `G` are the graphs isomorphic to a graph that
arises from `G` by finitely many deletions of an edge, deletions of an isolated vertex and
contractions of an edge. -/
theorem isMinor_iff_exists_isStepMinor [Finite V] :
    G.IsMinor H ↔
      ∃ (U : Type u) (K : SimpleGraph U), G.IsStepMinor K ∧ Nonempty (K ≃g H) := by
  refine ⟨fun h ↦ ?_, fun ⟨U, K, hK, ⟨e⟩⟩ ↦ hK.isMinor.trans (IsContained.isMinor ⟨e.symm.toCopy⟩)⟩
  induction hn : Nat.card V using Nat.strong_induction_on generalizing V with
  | _ n ih =>
    subst hn
    obtain ⟨M⟩ := isMinor_iff_nonempty.1 h
    by_cases hM : ∀ w, (M.branch w).Subsingleton
    · exact (M.isContained hM).exists_isStepMinor
    · -- contract an edge inside a branch set with at least two vertices
      simp only [not_forall, Set.not_subsingleton_iff] at hM
      obtain ⟨w, hw⟩ := hM
      have := hw.coe_sort
      obtain ⟨x, hx⟩ := M.nonempty_branch w
      obtain ⟨y, hxy⟩ := (M.connected w).preconnected.exists_adj_of_nontrivial ⟨x, hx⟩
      have hxy' : G.Adj x y := induce_adj.1 hxy
      obtain ⟨U, K, hK, hKH⟩ := ih _ (Finite.card_subtype_lt (x := (y : V)) (by simp))
        (M.contract hx y.property hxy'.ne).isMinor rfl
      exact ⟨U, K, (IsStepMinor.refl.contract hxy').trans hK, hKH⟩

end SimpleGraph
