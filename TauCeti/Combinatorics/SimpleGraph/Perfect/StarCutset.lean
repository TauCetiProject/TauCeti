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

## References

* V. Chvátal, *Star-cutsets and perfect graphs* (1985), for the star cutset lemma.
* N. Trotignon, *Perfect graphs: a survey*, Lemma 4.1 (p. 11), for the proof.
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

end SimpleGraph
