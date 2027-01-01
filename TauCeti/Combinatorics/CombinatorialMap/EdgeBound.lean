/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.EulerCharacteristic
import TauCeti.Combinatorics.CombinatorialMap.Connectivity
import TauCeti.Combinatorics.CombinatorialMap.DeleteEdge.Component
import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Basic
import TauCeti.Data.Set.Card
import TauCeti.GroupTheory.Perm.Cycle.Enumeration

/-!
# The number of edges of a simple graph in a planar map

A simple planar graph with `V ≥ 3` vertices has at most `3 V - 6` edges. This file proves this bound
for the graphs in a planar combinatorial map.

If the map itself has no loops and no multiple edges, and has at least three vertices, then all its
faces have degree at least `3`, and the bound is a consequence of Euler's formula. In general, let
`H` be a subgraph of the graph of the map, without loops and multiple edges. It need not be
connected and can have isolated vertices. Deleting the other edges of the map is not enough to
reduce to the first case: a map has no isolated vertices, so the deletion of the last edge at a
vertex also removes this vertex, and the deletion of another bridge breaks connectedness.

If at most two vertices are ends of edges in `H`, then `H` has at most two edges, and the bound
holds because `V ≥ 3`. Now let at least three vertices be ends of edges in `H`. The bound is then
proved by deleting and contracting edges of the map that are not in `H`. An edge between two
different faces can be deleted. An edge between two different vertices can be contracted, that is,
deleted in the dual map, if one of the vertices is not an end of an edge in `H`. Both operations
preserve the edges of `H` and the incidences between these edges and their ends. They also preserve
planarity, because the edges of `H` remain, so the new map is not empty. They need not preserve the
isolated vertices of `H`, but these only weaken the bound. When no such edge remains, the map has no
loops and no multiple edges, because all the edges that are not in `H` are bridges, and all its
vertices are ends of edges in `H`.

## Main statements

* `TauCeti.CombinatorialMap.IsConnected.three_le_faceDegree`: the faces of a connected map without
  loops and multiple edges have degree at least `3`, if there are finitely many vertices and at
  least three.
* `TauCeti.CombinatorialMap.IsPlanar.edgeCount_add_six_le`: a planar map with `V ≥ 3` vertices and
  without loops and multiple edges has at most `3 V - 6` edges.
* `TauCeti.CombinatorialMap.IsPlanar.ncard_edgeSet_add_six_le`: the same bound for every subgraph
  without loops and multiple edges of the graph of a planar map.

## References

* W. T. Tutte, *Combinatorial oriented maps*, Canad. J. Math. 31 (1979), 986-1004, §4 (deletion of
  an edge).
* R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics 173, Springer, 2017, §4.2 (the
  bound for plane graphs).
-/

open Function Set
open scoped Graph

public section

namespace TauCeti

namespace CombinatorialMap

variable {D : Type*} {M : CombinatorialMap D}

/-! ### Simple planar maps -/

/-- The faces of a connected map without loops and multiple edges have degree at least `3`, if the
map has finitely many vertices and at least three. The only face of the single edge has degree `2`,
and an infinite face has degree `0`. -/
theorem IsConnected.three_le_faceDegree [M.multigraph.Simple] (hM : M.IsConnected)
    (hV : 3 ≤ M.vertexCount) (d : D) : 3 ≤ M.faceDegree d := by
  have hpar := M.simple_multigraph_iff.1 ‹_›
  -- There are finitely many vertices, and a dart is determined by its two ends.
  have : Finite M.Vertex := Nat.finite_of_card_ne_zero (by rw [natCard_vertex]; omega)
  have : Finite D := Finite.of_injective (fun d ↦ (M.vertexOf d, M.vertexOf (M.α d)))
    fun d d' h ↦ hpar d d' (Prod.mk.inj h).1 (Prod.mk.inj h).2
  have hnext (x : D) : M.vertexOf (M.facePerm x) = M.vertexOf (M.α x) := by
    rw [facePerm_apply, vertexOf_σ]
  have hpos : 0 < M.faceDegree d := by
    rw [faceDegree_def]
    exact M.facePerm.minimalPeriod_pos d
  have hper : M.facePerm^[M.faceDegree d] d = d := by
    rw [faceDegree_def, iterate_minimalPeriod]
  by_contra! hlt
  obtain h | h : M.faceDegree d = 1 ∨ M.faceDegree d = 2 := by omega
  · rw [h, iterate_one] at hper
    exact (M.isLink_edgeOf d).ne (by rw [← hnext, hper])
  · rw [h, iterate_succ_apply, iterate_one] at hper
    -- The two darts of the face are opposite, and each of them is the only dart at its vertex.
    have hα : M.facePerm d = M.α d :=
      hpar _ _ (hnext d) (by rw [← hnext, hper, α_α])
    have hσα : M.σ (M.α d) = M.α d := by rwa [← facePerm_apply]
    have hσ : M.σ d = d := by rwa [hα, facePerm_apply, α_α] at hper
    have hD (x : D) : x = d ∨ x = M.α d := by
      refine (M.isConnected_iff_forall_invariant.1 hM).2 (fun x ↦ x = d ∨ x = M.α d) (fun x ↦ ?_)
        (fun x ↦ ?_) d x (Or.inl rfl)
      · rw [M.σ.injective.eq_iff' hσ, M.σ.injective.eq_iff' hσα]
      · rw [M.α.injective.eq_iff' (M.α_α d), M.α.injective.eq_iff, or_comm]
    have hcard : Nat.card D ≤ 2 := by
      rw [← ncard_univ, ← eq_univ_of_forall (s := {d, M.α d}) hD, ncard_pair (M.α_free d).symm]
    have h₁ := hM.vertexCount_le_edgeCount_add_one
    have h₂ := M.two_mul_edgeCount
    omega

/-- **The number of edges of a simple planar map.** A planar map without loops and multiple edges
that has `V ≥ 3` vertices has at most `3 V - 6` edges. -/
theorem IsPlanar.edgeCount_add_six_le [Finite D] [M.multigraph.Simple] (hM : M.IsPlanar)
    (hV : 3 ≤ M.vertexCount) : M.edgeCount + 6 ≤ 3 * M.vertexCount := by
  have hF := mul_faceCount_le_two_mul_edgeCount (hM.isConnected.three_le_faceDegree hV)
  have hχ := hM.vertexCount_sub_edgeCount_add_faceCount
  omega

/-! ### Simple graphs in planar maps -/

/-- The edges of the darts in `A` form a graph without loops and multiple edges: `A` is closed under
the edge involution, and a dart of `A` is determined by its start vertex and its end vertex. -/
private structure IsSimpleOn (M : CombinatorialMap D) (A : Set D) : Prop where
  α_mem : ∀ d ∈ A, M.α d ∈ A
  injOn : InjOn (fun d ↦ (M.vertexOf d, M.vertexOf (M.α d))) A

/-- If a dart is not in `A`, then neither dart of its edge is in `A`. -/
private theorem IsSimpleOn.subset_compl_pair {A : Set D} (h : M.IsSimpleOn A) {r : D} (hr : r ∉ A) :
    A ⊆ {r, M.α r}ᶜ := by
  rintro d hd (rfl | rfl)
  · exact hr hd
  · exact hr (by simpa using h.α_mem _ hd)

/-- The edge bound for the darts `A` of `M` follows from the edge bound for a map `N` on a set `s`
of darts of `M`, if `s` contains `A`, and `N` has the edges of `M` and identifies the same start
vertices of darts in `A`. -/
private theorem IsSimpleOn.ncard_add_le_of_subset {A s : Set D} {N : CombinatorialMap s}
    (h : M.IsSimpleOn A) (hA : A ⊆ s) (hNα : ∀ d, (N.α d : D) = M.α d)
    (hNv : ∀ d d' : s, d.val ∈ A → d'.val ∈ A →
      (N.vertexOf d = N.vertexOf d' ↔ M.vertexOf d = M.vertexOf d'))
    (hN : ∀ B : Set s, N.IsSimpleOn B → 3 ≤ (N.vertexOf '' B).ncard →
      B.ncard + 12 ≤ 6 * (N.vertexOf '' B).ncard)
    (h3 : 3 ≤ (M.vertexOf '' A).ncard) : A.ncard + 12 ≤ 6 * (M.vertexOf '' A).ncard := by
  set B : Set s := Subtype.val ⁻¹' A
  have hB : Subtype.val '' B = A := Subtype.image_preimage_coe s A ▸ inter_eq_right.2 hA
  have hcard : B.ncard = A.ncard := by rw [← hB, ncard_image_of_injective _ Subtype.val_injective]
  have himage : (N.vertexOf '' B).ncard = (M.vertexOf '' A).ncard := by
    have himage' := encard_image_eq_encard_image_of_eq_iff (I := B) (f := N.vertexOf)
      (g := M.vertexOf ∘ Subtype.val) fun d hd d' hd' ↦ hNv d d' hd hd'
    rw [ncard_def, himage', image_comp, hB, ncard_def]
  have hBα (d) (hd : d ∈ B) : N.α d ∈ B := by
    simpa only [B, mem_preimage, hNα] using h.α_mem _ hd
  rw [← hcard, ← himage]
  refine hN _ ⟨hBα, fun d hd d' hd' hdd' ↦ Subtype.ext (h.injOn hd hd' ?_)⟩ (himage ▸ h3)
  obtain ⟨hv, hv'⟩ := Prod.mk.inj hdd'
  refine Prod.ext ((hNv d d' hd hd').1 hv) ?_
  simpa only [hNα] using (hNv _ _ (hBα d hd) (hBα d' hd')).1 hv'

/-- If the edges of the darts outside `A` are bridges and those of the darts in `A` form a graph
without loops and multiple edges, then the map has no loops and no multiple edges. -/
private theorem IsSimpleOn.simple_multigraph {A : Set D} (h : M.IsSimpleOn A)
    (hbridge : ∀ r ∉ A, M.multigraph.IsBridge (M.edgeOf r)) : M.multigraph.Simple := by
  -- A dart outside `A` is determined by its two ends, because a loop is not a bridge and an edge
  -- with a parallel edge is not a bridge.
  have key (r : D) (hr : r ∉ A) (d : D) (hv : M.vertexOf r = M.vertexOf d)
      (hv' : M.vertexOf (M.α r) = M.vertexOf (M.α d)) : r = d := by
    by_contra hne
    have hlink := M.isLink_edgeOf d
    rw [← hv, ← hv'] at hlink
    refine (M.isLink_edgeOf r).not_isBridge_of_isLink_of_ne hlink (fun he ↦ ?_) (hbridge r hr)
    have hd : d = M.α r := (M.edgeOf_eq_edgeOf_iff.1 he.symm).resolve_left (Ne.symm hne)
    exact ((M.isLoopAt_edgeOf_iff r).2 (by rw [hv, hd])).not_isBridge (hbridge r hr)
  refine M.simple_multigraph_iff.2 fun d d' hv hv' ↦ ?_
  by_cases hd : d ∈ A
  · by_cases hd' : d' ∈ A
    · exact h.injOn hd hd' (Prod.ext hv hv')
    · exact (key d' hd' d hv.symm hv'.symm).symm
  · exact key d hd d' hv hv'

/-- The edge bound in terms of the number of darts: if the edges of the darts in `A` form a graph
without loops and multiple edges, and `V ≥ 3` vertices are ends of these edges, then `A` has at most
`6 V - 12` darts. -/
private theorem IsPlanar.ncard_add_le {n : ℕ} : ∀ {D : Type*} {M : CombinatorialMap D} [Finite D],
    Nat.card D = n → M.IsPlanar → ∀ A : Set D, M.IsSimpleOn A → 3 ≤ (M.vertexOf '' A).ncard →
      A.ncard + 12 ≤ 6 * (M.vertexOf '' A).ncard := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro D M _ hn hM A hA h3
  have hlt (r x : D) : Nat.card ({r, x}ᶜ : Set D) < n := by
    rw [← hn, Nat.card_coe_set_eq]
    exact ncard_lt_card (by simp)
  have hAne : A.Nonempty := (nonempty_of_ncard_ne_zero (s := M.vertexOf '' A) (by omega)).of_image
  -- An edge outside `A` with different faces on its two sides can be deleted.
  by_cases hdel : ∃ r ∉ A, M.faceOf r ≠ M.faceOf (M.α r)
  · obtain ⟨r, hr, hf⟩ := hdel
    have hsub := hA.subset_compl_pair hr
    have := (hAne.mono hsub).to_subtype
    exact hA.ncard_add_le_of_subset (N := M.deleteEdge r) hsub (by simp) (by simp)
      (ih _ (hlt _ _) rfl (hM.deleteEdge hf)) h3
  -- An edge outside `A` with two different ends, one of which is not an end of an edge in `A`, can
  -- be contracted.
  by_cases hcon : ∃ r ∉ A, M.vertexOf r ≠ M.vertexOf (M.α r) ∧ M.vertexOf r ∉ M.vertexOf '' A
  · -- Contracting an edge is deleting it in the dual.
    obtain ⟨r, hr, hv, hrA⟩ := hcon
    have hsub' : A ⊆ {r, M.dual.α r}ᶜ := by simpa using hA.subset_compl_pair hr
    have := (hAne.mono hsub').to_subtype
    have hf : M.dual.faceOf r ≠ M.dual.faceOf (M.dual.α r) := by simpa using hv
    refine hA.ncard_add_le_of_subset (N := (M.dual.deleteEdge r).dual) hsub' (by simp)
      (fun d d' hd hd' ↦ ?_)
      (ih _ (hlt _ _) rfl <|
        (isPlanar_dual_iff _).2 (((isPlanar_dual_iff M).2 hM).deleteEdge hf)) h3
    have h₁ : M.vertexOf d ≠ M.vertexOf r := fun h ↦ hrA ⟨d, hd, h⟩
    have h₂ : M.vertexOf d' ≠ M.vertexOf r := fun h ↦ hrA ⟨d', hd', h⟩
    rw [vertexOf_dual_eq_iff, faceOf_deleteEdge_eq_iff hf]
    simp only [faceOf_dual_eq_iff, dual_α]
    grind
  -- If there are no such edges, then the edges outside `A` are bridges.
  push Not at hdel hcon
  have hsimple := hA.simple_multigraph fun r hr ↦ hM.isBridge_edgeOf_iff.2 (hdel r hr).symm
  have hV : M.vertexOf '' A = univ := by
    refine eq_univ_of_forall fun v ↦ ?_
    obtain ⟨r, rfl⟩ := M.vertexOf_surjective v
    by_cases hr : r ∈ A
    · exact mem_image_of_mem _ hr
    · exact hcon r hr (M.isLink_edgeOf r).ne
  rw [hV, ncard_univ, natCard_vertex] at h3 ⊢
  have hE := hM.edgeCount_add_six_le h3
  have hAD : A.ncard ≤ 2 * M.edgeCount := M.two_mul_edgeCount ▸ ncard_le_card A
  omega

/-- **The number of edges of a simple graph in a planar map.** Let `H` be a subgraph of the graph of
a planar map. If `H` has no loops and no multiple edges, and has `V ≥ 3` vertices, then `H` has at
most `3 V - 6` edges. The graph `H` need not be connected, and the map can have loops and multiple
edges. -/
theorem IsPlanar.ncard_edgeSet_add_six_le [Finite D] (hM : M.IsPlanar) {H : Graph M.Vertex M.Edge}
    [H.Simple] (hH : H ≤ M.multigraph) (hV : 3 ≤ V(H).ncard) :
    E(H).ncard + 6 ≤ 3 * V(H).ncard := by
  set A : Set D := M.edgeOf ⁻¹' E(H)
  have hlink (d : D) (hd : d ∈ A) : H.IsLink (M.edgeOf d) (M.vertexOf d) (M.vertexOf (M.α d)) :=
    (hH.isLink_iff hd).2 (M.isLink_edgeOf d)
  have hA : M.IsSimpleOn A := ⟨fun d hd ↦ by simpa [A] using hd, (M.simple_iff_injOn hH).1 ‹_›⟩
  have hcard : A.ncard = 2 * E(H).ncard :=
    ncard_preimage_eq_two_mul_ncard (fun x y ↦ M.edgeOf_eq_edgeOf_iff.trans (by
      rw [eq_comm, eq_comm (a := y), M.α_involutive.eq_iff])) M.α_free
      (by simp [M.edgeOf_surjective.range_eq])
  have hle : (M.vertexOf '' A).ncard ≤ V(H).ncard := by
    refine ncard_le_ncard ?_
    rintro _ ⟨d, hd, rfl⟩
    exact (hlink d hd).left_mem
  by_cases h3 : 3 ≤ (M.vertexOf '' A).ncard
  · have := IsPlanar.ncard_add_le rfl hM A hA h3
    omega
  -- If at most two vertices are ends of edges of `H`, then `H` has at most two edges.
  have hprod : A.ncard ≤ ((M.vertexOf '' A) ×ˢ (M.vertexOf '' A)).ncard :=
    ncard_le_ncard_of_injOn (fun d ↦ (M.vertexOf d, M.vertexOf (M.α d)))
      (fun d hd ↦ ⟨mem_image_of_mem _ hd, mem_image_of_mem _ (hA.α_mem d hd)⟩) hA.injOn
  rw [ncard_prod] at hprod
  have h2 : (M.vertexOf '' A).ncard ≤ 2 := by omega
  have := Nat.mul_le_mul h2 h2
  omega

end CombinatorialMap

end TauCeti
