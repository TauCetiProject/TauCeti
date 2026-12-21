/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Matching.GallaiEdmonds.Basic
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.Matching.GallaiEdmonds.FactorCritical
import TauCeti.Combinatorics.SimpleGraph.Matching.GallaiEdmonds.PerfectMatching
import TauCeti.Combinatorics.SimpleGraph.Matching.GallaiEdmonds.TutteBerge

/-!
# Maximum matchings in the Gallai–Edmonds decomposition

`SimpleGraph.Subgraph.IsMaximumMatching.gallaiEdmonds` describes how every maximum matching
meets the three parts of a finite graph. It pairs the vertices of `A` with distinct components
of `G[D]` and matches `C` internally. Each component of `G[D]` has exactly one vertex not matched
inside the component, either unmatched or paired with a vertex of `A`.

Call these vertices of `D` the exceptions. Every component of `G[D]` is odd, so it needs an
exception. The number of such components is at least the number of odd components of `G − A`,
since a component lying entirely in `C` has a perfect matching. By Tutte–Berge equality at `A`,
this lower bound already accounts for all unmatched vertices and all partners of vertices of
`A`. Thus each component has just one exception and every partner of a vertex of `A` lies in `D`.

## References

* T. Gallai, *Maximale Systeme unabhängiger Kanten* (1964).
* J. Edmonds, *Paths, trees, and flowers* (1965).
* R. Diestel, *Graph Theory*, sixth edition, p. 47, for the counting argument following
  Theorem 2.2.3.
-/

public section

open Set

namespace SimpleGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V} {M : G.Subgraph}

/-- Every odd component of `G − A` contains a component of `G[D]`: otherwise the matching
on `C` would match all its vertices internally. -/
private lemma numOddComponents_gallaiEdmondsA_le_card (G : SimpleGraph V) :
    G.numOddComponents G.gallaiEdmondsA ≤
      Nat.card (G.induce G.gallaiEdmondsD).ConnectedComponent := by
  let H := (⊤ : G.Subgraph).deleteVerts G.gallaiEdmondsA
  have hsub : G.gallaiEdmondsD ⊆ H.verts := by
    intro x hx
    have hxA := Set.disjoint_left.mp disjoint_gallaiEdmondsD_gallaiEdmondsA hx
    simpa [H] using hxA
  let f : G.induce G.gallaiEdmondsD →g H.coe :=
    ⟨inclusion hsub, fun {x y} hxy ↦ by
      have hx := hsub x.property
      have hy := hsub y.property
      simp [H] at hx hy
      simpa [H, hx, hy] using hxy⟩
  obtain ⟨N, hN, hNC⟩ := G.exists_isMatching_verts_eq_gallaiEdmondsC
  have hcov : H.coe.oddComponents ⊆ ConnectedComponent.map f '' univ := by
    intro c hc
    by_contra hmiss
    have hC : Subtype.val '' c.supp ⊆ N.verts := by
      rintro _ ⟨x, hx, rfl⟩
      rw [hNC, mem_gallaiEdmondsC_iff]
      refine ⟨fun hD ↦ hmiss ?_, by simpa [H] using x.property⟩
      exact ⟨_, mem_univ _, (ConnectedComponent.map_mk f ⟨x, hD⟩).trans ((c.mem_supp_iff x).mp hx)⟩
    have he := hN.even_ncard_of_forall_adj_mem hC fun _ _ hx hxy ↦ by
      by_contra hy
      have hyA := ConnectedComponent.mem_of_mem_image_val_supp_of_adj hx hy hxy.adj_sub
      exact Set.disjoint_left.mp disjoint_gallaiEdmondsA_gallaiEdmondsC hyA (hNC ▸ hxy.snd_mem)
    rw [ncard_image_of_injective _ Subtype.val_injective] at he
    exact (Nat.not_even_iff_odd.mpr hc) he
  rw [numOddComponents_def, ← ncard_univ]
  exact (ncard_le_ncard hcov).trans (ncard_image_le (toFinite _))

namespace Subgraph

/-- Each component of `G[D]` contains a vertex with no matching partner in `D`. -/
private lemma exists_not_matched_in_gallaiEdmondsD (hM : M.IsMatching)
    (c : (G.induce G.gallaiEdmondsD).ConnectedComponent) :
    ∃ x ∈ c.supp, ¬∃ y ∈ G.gallaiEdmondsD, M.Adj x y := by
  by_contra! h
  have hodd := c.isFactorCriticalOn_image_val_supp_gallaiEdmondsD.odd_ncard (toFinite _)
  refine Nat.not_even_iff_odd.mpr hodd (hM.even_ncard_of_forall_adj_mem ?_ ?_)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, -, hxy⟩ := h x hx
    exact hxy.fst_mem
  · rintro _ y ⟨x, hx, rfl⟩ hxy
    obtain ⟨z, hz, hxz⟩ := h x hx
    exact ConnectedComponent.mem_image_val_supp_of_adj ⟨x, hx, rfl⟩ hxy.adj_sub
      (hM.eq_of_adj_left hxz hxy ▸ hz)

/-- Tutte–Berge equality at `A`, counting unmatched vertices instead of matching edges. -/
private lemma ncard_compl_verts_add_ncard_gallaiEdmondsA (hM : M.IsMaximumMatching) :
    M.vertsᶜ.ncard + G.gallaiEdmondsA.ncard = G.numOddComponents G.gallaiEdmondsA := by
  have h := G.two_mul_matchingNum_add_numOddComponents_gallaiEdmondsA
  rw [← hM.encard_edgeSet_eq, ← hM.isMatching.encard_verts, ← encard_add_encard_compl M.verts,
    add_assoc] at h
  apply ENat.natCast_inj.mp
  rw [Nat.cast_add, (toFinite _).cast_ncard_eq, (toFinite _).cast_ncard_eq]
  exact WithTop.add_left_cancel (toFinite M.verts).encard_lt_top.ne h.symm

/-- Each vertex of `A` has a partner in `D`, and no two exceptions lie in the same component
of `G[D]`. -/
private lemma gallaiEdmonds_exceptions (hM : M.IsMaximumMatching) :
    (∀ a ∈ G.gallaiEdmondsA, ∃ d ∈ G.gallaiEdmondsD, M.Adj a d) ∧
      InjOn (G.induce G.gallaiEdmondsD).connectedComponentMk
        {x | ¬∃ y ∈ G.gallaiEdmondsD, M.Adj x y} := by
  let T : Set G.gallaiEdmondsD := {x | ¬∃ y ∈ G.gallaiEdmondsD, M.Adj x y}
  have hpartner (a : G.gallaiEdmondsA) : ∃ y, M.Adj a y :=
    (hM.isMatching (hM.mem_verts_of_notMem_gallaiEdmondsD
      (mem_gallaiEdmondsA_iff.mp a.property).1)).exists
  choose p hp using hpartner
  have hinj : Function.Injective p := fun a b hab ↦
    Subtype.ext (hM.isMatching.eq_of_adj_right (hp a) (hab ▸ hp b))
  have hsub : Subtype.val '' T ⊆ M.vertsᶜ ∪ range p := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases h : (x : V) ∈ M.verts
    · obtain ⟨y, hxy, -⟩ := hM.isMatching h
      have hy : y ∈ G.gallaiEdmondsA :=
        mem_gallaiEdmondsA_iff.mpr ⟨fun hy ↦ hx ⟨y, hy, hxy⟩, x, x.property, hxy.adj_sub.symm⟩
      exact Or.inr ⟨⟨y, hy⟩, hM.isMatching.eq_of_adj_left (hp ⟨y, hy⟩) hxy.symm⟩
    · exact Or.inl h
  have hsurj : (G.induce G.gallaiEdmondsD).connectedComponentMk '' T = univ := by
    refine eq_univ_of_forall fun c ↦ ?_
    obtain ⟨x, hx, hxT⟩ := exists_not_matched_in_gallaiEdmondsD hM.isMatching c
    exact ⟨x, hxT, (c.mem_supp_iff x).mp hx⟩
  -- The upper bound on the number of exceptions is no larger than their image in components.
  have hle : (M.vertsᶜ ∪ range p).ncard ≤
      ((G.induce G.gallaiEdmondsD).connectedComponentMk '' T).ncard := by
    apply (ncard_union_le _ _).trans
    rw [ncard_range_of_injective hinj, Nat.card_coe_set_eq,
      ncard_compl_verts_add_ncard_gallaiEdmondsA hM, hsurj, ncard_univ]
    exact numOddComponents_gallaiEdmondsA_le_card G
  have heq : Subtype.val '' T = M.vertsᶜ ∪ range p := by
    apply eq_of_subset_of_ncard_le hsub
    rw [ncard_image_of_injective _ Subtype.val_injective]
    exact hle.trans (ncard_image_le (toFinite _))
  constructor
  · intro a ha
    have hpD : range p ⊆ G.gallaiEdmondsD :=
      subset_union_right.trans (heq ▸ Subtype.coe_image_subset _ T)
    exact ⟨p ⟨a, ha⟩, hpD (mem_range_self _), hp ⟨a, ha⟩⟩
  · refine injOn_of_ncard_image_eq ?_ (toFinite T)
    refine le_antisymm (ncard_image_le (toFinite _)) (le_trans ?_ hle)
    rw [← heq, ncard_image_of_injective _ Subtype.val_injective]

/-- **Maximum matchings in the Gallai–Edmonds decomposition.** Every maximum matching pairs
`A` into distinct components of `G[D]` and matches `C` internally. In each component of `G[D]`
exactly one vertex has no partner inside that component. -/
theorem IsMaximumMatching.gallaiEdmonds (hM : M.IsMaximumMatching) :
    (∀ a ∈ G.gallaiEdmondsA, ∃ d ∈ G.gallaiEdmondsD, M.Adj a d) ∧
      (∀ a ∈ G.gallaiEdmondsA, ∀ b ∈ G.gallaiEdmondsA, ∀ (d d' : G.gallaiEdmondsD),
        M.Adj a d → M.Adj b d' →
          (G.induce G.gallaiEdmondsD).connectedComponentMk d =
            (G.induce G.gallaiEdmondsD).connectedComponentMk d' → a = b) ∧
      (∀ x ∈ G.gallaiEdmondsC, ∃ y ∈ G.gallaiEdmondsC, M.Adj x y) ∧
      (∀ c : (G.induce G.gallaiEdmondsD).ConnectedComponent,
        {x ∈ Subtype.val '' c.supp | ¬∃ y ∈ Subtype.val '' c.supp, M.Adj x y}.ncard = 1) := by
  obtain ⟨hA, hinj⟩ := gallaiEdmonds_exceptions hM
  refine ⟨hA, ?_, ?_, ?_⟩
  · intro a ha b hb d d' had hbd heq
    have hnot {a : V} (ha : a ∈ G.gallaiEdmondsA) {d : V} (had : M.Adj a d) :
        ¬∃ y ∈ G.gallaiEdmondsD, M.Adj d y := by
      rintro ⟨y, hy, hdy⟩
      exact (mem_gallaiEdmondsA_iff.mp ha).1 (hM.isMatching.eq_of_adj_left hdy had.symm ▸ hy)
    have hdd' := hinj (hnot ha had) (hnot hb hbd) heq
    subst d'
    exact hM.isMatching.eq_of_adj_right had hbd
  · intro x hx
    have hxD := (mem_gallaiEdmondsC_iff.mp hx).1
    obtain ⟨y, hxy, -⟩ := hM.isMatching (hM.mem_verts_of_notMem_gallaiEdmondsD hxD)
    refine ⟨y, mem_gallaiEdmondsC_iff.mpr ⟨fun hy ↦
      not_adj_of_mem_gallaiEdmondsC_of_mem_gallaiEdmondsD hx hy hxy.adj_sub, fun hy ↦ ?_⟩, hxy⟩
    obtain ⟨d, hd, hyd⟩ := hA y hy
    exact hxD (hM.isMatching.eq_of_adj_left hyd hxy.symm ▸ hd)
  · intro c
    obtain ⟨x, hx, hxT⟩ := exists_not_matched_in_gallaiEdmondsD hM.isMatching c
    apply ncard_eq_one.mpr
    refine ⟨x, eq_singleton_iff_unique_mem.mpr ⟨⟨⟨x, hx, rfl⟩, ?_⟩, ?_⟩⟩
    · rintro ⟨y, hy, hxy⟩
      exact hxT ⟨y, Subtype.coe_image_subset _ c.supp hy, hxy⟩
    · rintro _ ⟨⟨z, hz, rfl⟩, hzT⟩
      have heq := ((c.mem_supp_iff z).mp hz).trans ((c.mem_supp_iff x).mp hx).symm
      refine congrArg Subtype.val (hinj ?_ hxT heq)
      rintro ⟨y, hy, hzy⟩
      exact hzT ⟨y, ConnectedComponent.mem_image_val_supp_of_adj ⟨z, hz, rfl⟩ hzy.adj_sub hy, hzy⟩

end Subgraph

end SimpleGraph
