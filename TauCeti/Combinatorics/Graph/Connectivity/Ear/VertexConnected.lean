/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.Ear.Basic
public import TauCeti.Combinatorics.Graph.Connectivity.VertexConnectivity

/-!
# Vertex connectivity from open ear decompositions

This file proves the soundness half of Whitney's open ear characterization for multigraphs:
adjoining an open ear to a `2`-vertex-connected multigraph keeps it `2`-vertex-connected. Hence a
stage graph of an ear decomposition adding only open ears, and in particular its final graph, is
`2`-vertex-connected exactly when it has at least three vertices. No finiteness assumption is
needed.

Vertex connectivity of a multigraph is that of its simplification, so loops and parallel edges
matter only through the vertex count. An open ear decomposition may start from a loop or from two
parallel edges, which span fewer than three vertices; its stages then stay on those vertices until
an ear with an internal vertex is added, and that ear together with an edge joining its ends is a
cycle through every vertex. A closed ear with an internal vertex cannot be adjoined in this way,
since its base vertex separates the new vertices from the rest.

After deleting at most one vertex, each new internal vertex of an open ear still reaches an end of
the ear along the ear itself, and these ends lie in the old graph, which remains connected.

## Main declarations

* `Graph.Ear.isVertexConnected_two_add`: adjoining an open ear preserves
  `2`-vertex-connectivity.
* `Graph.EarStart.isVertexConnected_two_iff`: an initial graph is `2`-vertex-connected exactly
  when it has at least three vertices.
* `Graph.EarDecomposition.isVertexConnected_two_graphAfter_iff` and
  `Graph.EarDecomposition.isVertexConnected_two_iff`: a stage graph, or the final graph, of an ear
  decomposition adding only open ears is `2`-vertex-connected exactly when it has at least three
  vertices.

## References

* R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics 173, Springer, 2017,
  Proposition 3.1.1.
-/

public section

universe u v

namespace Graph

variable {α : Type u} {β : Type v} {G H : Graph α β}

namespace Ear

/-- Adjoining an open ear to a `2`-vertex-connected multigraph preserves
`2`-vertex-connectivity. No finiteness assumption is needed. -/
theorem isVertexConnected_two_add (ear : G.Ear H) (he : ear.kind = .open)
    (hH : H.IsVertexConnected 2) : ear.add.IsVertexConnected 2 := by
  rw [isVertexConnected_iff] at hH ⊢
  refine ⟨hH.1.trans (Set.encard_le_encard ear.base_le_add.vertexSet_mono), ?_⟩
  intro X hX u v hu hv huX hvX
  have hXs : X.Subsingleton :=
    Set.encard_le_one_iff_subsingleton.mp (Order.le_of_lt_add_one hX)
  -- Every remaining vertex of the enlarged graph reaches a remaining vertex of `H`.
  have key : ∀ w ∈ V(ear.add), w ∉ X →
      ∃ w' ∈ V(H), w' ∉ X ∧ (ear.add.deleteVerts X).Reachable w w' := by
    intro w hw hwX
    rw [vertexSet_add] at hw
    rcases hw with hwH | hwEar
    · exact ⟨w, hwH, hwX, Reachable.refl (by simpa using ⟨Or.inl hwH, hwX⟩)⟩
    cases ear with
    | closed => exact absurd he (by simp)
    | @«open» hHG s t p hp hs ht hst hinter hedges =>
      set e₀ := Ear.open hHG p hp hs ht hst hinter hedges
      -- Follow the ear inside the enlarged graph towards one of its two ends.
      let pA : e₀.add.Walk s t := p.transfer e₀.add_le fun f hf ↦
        e₀.edges_toWalk_subset_edgeSet_add (by rw [Ear.toWalk_open]; exact hf)
      have hpA : pA.IsPath := (Walk.isPath_transfer _ p _).mpr hp
      have hwA : w ∈ pA.support := by
        rw [Walk.support_transfer]
        simpa [e₀] using hwEar
      rcases hpA.reachable_deleteVerts_or_reachable_deleteVerts
          (e₀.base_le_add.vertexSet_mono hs) hwA hXs hwX with hws | hwt
      · exact ⟨s, hs, (notMem_of_reachable_deleteVerts hws).2, hws⟩
      · exact ⟨t, ht, (notMem_of_reachable_deleteVerts hwt).2, hwt⟩
  obtain ⟨u', hu'H, hu'X, hu'⟩ := key u hu huX
  obtain ⟨v', hv'H, hv'X, hv'⟩ := key v hv hvX
  exact hu'.trans (((hH.2 hX hu'H hv'H hu'X hv'X).mono
    (deleteVerts_mono_left ear.base_le_add X)).trans hv'.symm)

/-- Adjoining an open ear to a connected multigraph on at most two vertices gives a
`2`-vertex-connected multigraph once there are at least three vertices: the ear and an edge
joining its two ends form a cycle through every vertex. -/
private theorem isVertexConnected_two_add_of_encard_le_two (ear : G.Ear H)
    (he : ear.kind = .open) (hH : H.Connected) (hV : V(H).encard ≤ 2)
    (h3 : 3 ≤ V(ear.add).encard) : ear.add.IsVertexConnected 2 := by
  cases ear with
  | closed => exact absurd he (by simp)
  | @«open» hHG s t p hp hs ht hst hinter hedges =>
    set e₀ := Ear.open hHG p hp hs ht hst hinter hedges
    have hVH : {s, t} = V(H) := (Set.toFinite _).eq_of_subset_of_encard_le
      (Set.insert_subset hs (Set.singleton_subset_iff.mpr ht)) (hV.trans (Set.encard_pair hst).ge)
    obtain ⟨f, hf⟩ := hH.adj_of_vertexSet_eq_pair hVH.symm hst
    -- The ear followed by `f` back to `s` is a cycle through every vertex of `e₀.add`.
    have hfG : G.IsLink f t s := (hf.mono hHG).symm
    have hsp : s ∉ p.support.tail := by
      have hp' := (Walk.isPath_def _).mp hp
      rw [← p.cons_tail_support, List.nodup_cons] at hp'
      exact hp'.1
    have hc : (p.append hfG.toWalk).IsCycle := hp.isCycle_append
      (hfG.isPath_toWalk_iff.mpr hst.symm)
      (by simpa [IsLink.support_toWalk] using hsp)
      (by simpa [IsLink.edges_toWalk] using fun hfp ↦ hedges f hfp hf.edge_mem)
      (.inl (Nat.pos_of_ne_zero fun h ↦ hst (p.eq_of_length_eq_zero h)))
    let cA : e₀.add.Walk s s := (p.append hfG.toWalk).transfer e₀.add_le fun g hg ↦ by
      rw [Walk.edges_append, IsLink.edges_toWalk, List.mem_append, List.mem_singleton] at hg
      rcases hg with hg | rfl
      · exact e₀.edges_toWalk_subset_edgeSet_add (by rw [Ear.toWalk_open]; exact hg)
      · exact e₀.base_le_add.edgeSet_mono hf.edge_mem
    have hcA : cA.IsCycle := (Walk.isCycle_transfer _ _ _).mpr hc
    have hVc : V(e₀.add.walkGraph cA) = V(e₀.add) := by
      ext z
      simp only [Walk.vertexSet_walkGraph, Set.mem_ofPred_eq, cA, Walk.support_transfer,
        Walk.support_append, IsLink.support_toWalk, vertexSet_add, ← hVH, e₀, toGraph_open,
        Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, List.mem_append]
      constructor
      · rintro (hz | hz)
        · exact .inr hz
        · simp only [List.tail_cons, List.mem_singleton] at hz
          exact .inl (.inl hz)
      · rintro ((rfl | rfl) | hz)
        · exact .inl p.start_mem_support
        · exact .inl p.end_mem_support
        · exact .inl hz
    refine IsVertexConnected.mono hcA.walkGraph_le hVc
      (hcA.isVertexConnected_two_walkGraph_iff.mpr ?_)
    have h := hcA.encard_vertexSet_walkGraph
    rw [hVc] at h
    exact_mod_cast h ▸ h3

end Ear

namespace EarStart

/-- The initial graph of an ear decomposition is `2`-vertex-connected exactly when it has at least
three actual vertices: a single vertex, a loop and two parallel edges have fewer. -/
theorem isVertexConnected_two_iff {K : Graph α β} (start : G.EarStart K) :
    K.IsVertexConnected 2 ↔ 3 ≤ V(K).encard := by
  cases start with
  | vertex v =>
    refine iff_of_false (fun h ↦ ?_) (by simp)
    have h3 := h.add_one_le_encard
    simp only [vertexSet_noEdge, Set.encard_singleton] at h3
    norm_num at h3
  | cycle c hc =>
    rw [hc.isVertexConnected_two_walkGraph_iff, hc.encard_vertexSet_walkGraph]
    exact_mod_cast Iff.rfl

end EarStart

namespace EarDecomposition

/-- A stage graph of an ear decomposition adding only open ears is `2`-vertex-connected exactly
when it has at least three vertices. Starting from a loop or from two parallel edges, the stages
stay on at most two vertices until an ear with an internal vertex is added. -/
theorem isVertexConnected_two_graphAfter_iff (d : G.EarDecomposition H)
    (hd : ∀ i, d.kindAt i = .open) (i : Fin (d.length + 1)) :
    (d.graphAfter i).IsVertexConnected 2 ↔ 3 ≤ V(d.graphAfter i).encard := by
  refine ⟨fun h ↦ le_of_eq_of_le (by norm_num) h.add_one_le_encard, ?_⟩
  refine d.graphAfter_induction (P := fun K ↦ 3 ≤ V(K).encard → K.IsVertexConnected 2)
    (by
      rw [initial_eq_graphAfter]
      exact d.start.isVertexConnected_two_iff.mpr)
    (fun j hj h3 ↦ ?_) i
  have hopen : (d.earAt j).2.kind = .open := (d.kindAt_eq j).symm.trans (hd j)
  rw [← d.earAt_fst j] at hj
  by_cases hK : 3 ≤ V((d.earAt j).1).encard
  · exact (d.earAt j).2.isVertexConnected_two_add hopen (hj hK)
  · refine Ear.isVertexConnected_two_add_of_encard_le_two (d.earAt j).2 hopen
      ((d.earAt_fst j).symm ▸ d.connected_graphAfter j.castSucc) ?_ h3
    exact Order.le_of_lt_add_one ((not_le.mp hK).trans_eq (by norm_num))

/-- The final graph of an ear decomposition adding only open ears, in particular of an open ear
decomposition, is `2`-vertex-connected exactly when it has at least three vertices. -/
theorem isVertexConnected_two_iff (d : G.EarDecomposition H) (hd : ∀ i, d.kindAt i = .open) :
    H.IsVertexConnected 2 ↔ 3 ≤ V(H).encard :=
  d.graphAfter_last ▸ d.isVertexConnected_two_graphAfter_iff hd (Fin.last d.length)

end EarDecomposition

end Graph
