/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Connectivity.StarCutset
public import TauCeti.Combinatorics.SimpleGraph.Perfect.MinimalImperfect

import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.Perfect.IndepSet

/-!
# Chvátal's star cutset lemma

A star cutset is a set of vertices whose deletion leaves at least two connected components
and which has a centre adjacent to every other vertex of the set.
`SimpleGraph.IsMinimalImperfect.not_isStarCutset` rules out this kind of separation in a minimal
imperfect graph. By `SimpleGraph.isStarCutset_singleton_iff`, deleting any single vertex of
such a graph leaves a preconnected graph.

The lemma has the following consequences for a minimal imperfect graph `G`, which are the forms in
which it is used in the homogeneous pair lemma.

* `SimpleGraph.IsMinimalImperfect.connected`, `SimpleGraph.IsMinimalImperfect.connected_compl`:
  `G` and its complement are connected.
* `SimpleGraph.IsMinimalImperfect.preconnected_induce_compl_of_isClique`: `G` has no clique
  cutset.
* `SimpleGraph.IsMinimalImperfect.exists_notMem_adj_and_not_adj_of_not_adj`: an outside
  nonneighbour of a prescribed vertex in a nontrivial set can be chosen to see the set.
* `SimpleGraph.IsMinimalImperfect.exists_notMem_adj_and_not_adj`: `G` has no homogeneous set, a
  set of at least two vertices, missing some vertex, to which every other vertex is complete or
  anticomplete.

## References

* V. Chvátal, *Star-cutsets and perfect graphs* (1985), for the star cutset lemma.
* N. Trotignon, *Perfect graphs: a survey*, Lemma 4.1 (p. 11), for the proof.
* V. Chvátal and N. Sbihi, *Bull-free Berge graphs are perfect*, Graphs and Combinatorics **3**
  (1987), 127–139, The Results, for the absence of homogeneous sets.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- **Chvátal's star cutset lemma**. No minimal imperfect graph has a star cutset. -/
theorem IsMinimalImperfect.not_isStarCutset (hG : G.IsMinimalImperfect) (S : Set V) :
    ¬G.IsStarCutset S := by
  -- Suppose a minimal imperfect graph has a star cutset. Take one component of the remaining
  -- graph on one side and all other components on the other. Each side together with the cutset
  -- is perfect, so it has an independent set through the centre meeting every maximum clique
  -- of that side. Their union is independent and meets every maximum clique of G, contrary to
  -- `SimpleGraph.IsMinimalImperfect.exists_isNClique_cliqueNum_disjoint`.
  intro hS
  obtain ⟨⟨s, hs, hstar⟩, hd⟩ := isStarCutset_def.mp hS
  -- Split the remaining vertices into one component and the rest.
  rw [← subsingleton_connectedComponent_iff, not_subsingleton_iff_nontrivial] at hd
  obtain ⟨C, D, hCD⟩ := nontrivial_iff.mp hd
  let X := Subtype.val '' C.supp
  let Y := Sᶜ \ X
  have hX : X.Nonempty := C.nonempty_supp.image _
  have hY : Y.Nonempty := ConnectedComponent.sdiff_image_val_supp_nonempty_of_ne hCD
  have hsX : s ∈ Xᶜ := fun hx ↦ Subtype.coe_image_subset _ _ hx hs
  have hsY : s ∈ Yᶜ := fun hy ↦ hy.1 hs
  have := hG.finite
  have hside {A : Set V} (hA : A.Nonempty) (hsA : s ∈ Aᶜ) :
      ∃ I ⊆ Aᶜ, s ∈ I ∧ G.IsIndepSet I ∧ G.CliqueFreeOn (Aᶜ \ I) G.cliqueNum := by
    obtain ⟨I, hIA, hsI, hI, hmeet⟩ :=
      (hG.isPerfect_induce (Set.compl_ne_univ.2 hA)).colorable_cliqueNum
        |>.exists_isIndepSet_subset_forall_isNClique_cliqueNum_not_disjoint hsA
    -- A clique of the whole graph's maximum size in this side would also be maximum here.
    refine ⟨I, hIA, hsI, hI, CliqueFreeOn.mono G (G.cliqueNum_induce_le Aᶜ) ?_⟩
    intro K hK hcl
    obtain ⟨hsub, hd⟩ := Set.subset_sdiff.mp hK
    exact hmeet K hsub hcl hd
  obtain ⟨I, hIY, hsI, hI, hfreeI⟩ := hside hY hsY
  obtain ⟨J, hJX, hsJ, hJ, hfreeJ⟩ := hside hX hsX
  -- Each set meets S only in s. An edge between the sets would have to cross the split.
  have hout {A : Set V} (hA : G.IsIndepSet A) (hsA : s ∈ A) {x : V} (hx : x ∈ A)
      (hne : x ≠ s) : x ∈ Sᶜ := fun hxS ↦ hA hsA hx hne.symm (hstar x hxS hne)
  have hIJ : G.IsIndepSet (I ∪ J) := by
    rw [isIndepSet_iff]
    refine Set.pairwise_union.mpr ⟨hI, hJ, fun x hx y hy hne ↦ ?_⟩
    rw [G.adj_comm y x, and_self]
    intro hxy
    have hxS := hout hI hsI hx (by rintro rfl; exact hJ hsJ hy hne hxy)
    have hyS := hout hJ hsJ hy (by rintro rfl; exact hI hx hsI hne hxy)
    have hxX : x ∈ X := by_contra fun h ↦ hIY hx ⟨hxS, h⟩
    exact hJX hy (ConnectedComponent.mem_image_val_supp_of_adj hxX hxy hyS)
  -- A maximum clique avoiding both sets would have to meet both X and Y.
  obtain ⟨K, hK, hdK⟩ := hG.exists_isNClique_cliqueNum_disjoint hIJ ⟨s, .inl hsI⟩
  obtain ⟨hdI, hdJ⟩ := Set.disjoint_union_right.mp hdK
  obtain ⟨x, hxK, hxX⟩ := Set.not_disjoint_iff.mp fun hx ↦
    hfreeJ (Set.subset_sdiff.mpr ⟨hx.subset_compl_right, hdJ⟩) hK
  refine hfreeI (Set.subset_sdiff.mpr ⟨?_, hdI⟩) hK
  intro y hyK hyY
  have hne := ne_of_mem_of_not_mem hxX hyY.2
  exact hyY.2 (ConnectedComponent.mem_image_val_supp_of_adj hxX (hK.isClique hxK hyK hne) hyY.1)

/-! ### Consequences of the star cutset lemma -/

namespace IsMinimalImperfect

variable (hG : G.IsMinimalImperfect)
include hG

/-- A minimal imperfect graph is connected. -/
theorem connected : G.Connected := by
  -- Two vertices `a`, `b` in different components give the star cutset `{a}`: the vertex `a` has
  -- a neighbour `x`, since it is not dominated by `b`, and `x` is still separated from `b`.
  have := hG.nonempty
  refine ⟨fun a b ↦ by_contra fun hab ↦ ?_⟩
  have hba : b ≠ a := by rintro rfl; exact hab .rfl
  obtain ⟨x, hx, -⟩ := Set.not_subset.1 (hG.not_neighborSet_subset hba.symm)
  refine hG.not_isStarCutset {a} (isStarCutset_singleton_iff.2 fun hp ↦ hab ?_)
  have hr := (hp ⟨x, (G.ne_of_adj hx).symm⟩ ⟨b, hba⟩).map (Embedding.induce _).toHom
  exact (Adj.reachable hx).trans hr

/-- The complement of a minimal imperfect graph is connected. -/
theorem connected_compl : Gᶜ.Connected :=
  hG.compl.connected

/-- A minimal imperfect graph has no clique cutset: deleting a clique leaves a preconnected graph.
For the empty clique this is the preconnectedness of the graph itself. -/
theorem preconnected_induce_compl_of_isClique {S : Set V} (hS : G.IsClique S) :
    (G.induce Sᶜ).Preconnected := by
  obtain rfl | ⟨s, hs⟩ := S.eq_empty_or_nonempty
  · rw [Set.compl_empty, G.induceUnivIso.preconnected_iff]
    exact hG.connected.preconnected
  -- a nonempty clique is a star cutset with any of its vertices as centre
  by_contra h
  exact hG.not_isStarCutset S (isStarCutset_def.2 ⟨⟨s, hs, fun x hx hxs ↦ hS hs hx hxs.symm⟩, h⟩)

/-- In a minimal imperfect graph, if a vertex `q` of a nontrivial set `Q` has a nonneighbour
outside `Q`, then some nonneighbour of `q` outside `Q` has a neighbour in `Q`. -/
theorem exists_notMem_adj_and_not_adj_of_not_adj {Q : Set V} {q q' w : V}
    (hq : q ∈ Q) (hq' : q' ∈ Q) (hne : q' ≠ q) (hw : w ∉ Q) (hwq : ¬G.Adj w q) :
    ∃ y ∉ Q, ∃ x ∈ Q, G.Adj y x ∧ ¬G.Adj y q := by
  -- Otherwise deleting `q` and its outside neighbours would separate the rest of `Q`
  -- from the remaining outside vertices.
  let S := insert q {x | x ∉ Q ∧ G.Adj x q}
  have hcen : ∀ x ∈ S, x ≠ q → G.Adj q x := by
    rintro x (rfl | ⟨-, hx⟩) hxq
    · exact (hxq rfl).elim
    · exact hx.symm
  have hp : (G.induce Sᶜ).Preconnected := by
    by_contra h
    exact hG.not_isStarCutset S (isStarCutset_def.2 ⟨⟨q, Set.mem_insert q _, hcen⟩, h⟩)
  -- an edge of `G - S` would join `Q` to a vertex outside both `Q` and `S`
  have hq'S : q' ∈ Sᶜ := by
    rintro (h | ⟨h, -⟩)
    exacts [hne h, h hq']
  have hwS : w ∈ Sᶜ := by
    rintro (rfl | ⟨-, h⟩)
    exacts [hw hq, hwq h]
  obtain ⟨x, hx, y, hy, hxy⟩ := hp.exists_adj_of_mem_of_notMem (s := {x : ↥Sᶜ | x.val ∈ Q})
    (a := ⟨q', hq'S⟩) (b := ⟨w, hwS⟩) hq' hw
  exact ⟨y, hy, x, hx, (induce_adj.mp hxy).symm, fun h ↦ y.property (.inr ⟨hy, h⟩)⟩

/-- A minimal imperfect graph has no homogeneous set: if a set `Q` of vertices has at least two
elements and misses some vertex, then some vertex outside `Q` has both a neighbour and a
nonneighbour in `Q`. -/
theorem exists_notMem_adj_and_not_adj {Q : Set V} (hQ : Q.Nontrivial) (hQc : Qᶜ.Nonempty) :
    ∃ v ∉ Q, ∃ x ∈ Q, ∃ y ∈ Q, G.Adj v x ∧ ¬G.Adj v y := by
  obtain ⟨v, hv⟩ := hQc
  obtain ⟨q, hq, q', hq', hne⟩ := hQ
  by_cases hvq : G.Adj v q
  · obtain ⟨y, hy, x, hx, hyx, hyq⟩ :=
      hG.compl.exists_notMem_adj_and_not_adj_of_not_adj hq hq' hne.symm hv
        (fun h ↦ ((compl_adj G v q).mp h).2 hvq)
    have hyq' : G.Adj y q := by
      by_contra h
      exact hyq ((compl_adj G y q).mpr ⟨(ne_of_mem_of_not_mem hq hy).symm, h⟩)
    exact ⟨y, hy, q, hq, x, hx, hyq', ((compl_adj G y x).mp hyx).2⟩
  · obtain ⟨y, hy, x, hx, hyx, hyq⟩ :=
      hG.exists_notMem_adj_and_not_adj_of_not_adj hq hq' hne.symm hv hvq
    exact ⟨y, hy, x, hx, q, hq, hyx, hyq⟩

end IsMinimalImperfect

end SimpleGraph
