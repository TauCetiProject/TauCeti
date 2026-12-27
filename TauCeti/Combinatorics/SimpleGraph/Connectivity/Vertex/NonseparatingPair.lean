/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Connectivity.CutVertex

import TauCeti.Combinatorics.SimpleGraph.Metric

/-!
# Nonseparating pairs of neighbours

In a finite preconnected graph of minimum degree at least three with no cut vertex, unless
the graph is complete, some vertex has two distinct nonadjacent neighbours whose deletion
preserves preconnectedness
(`SimpleGraph.Preconnected.exists_adj_adj_not_adj_ne_preconnected_induce_compl_pair`).

This is the structural step in Lovász's proof of Brooks' theorem. We find the pair by
maximising a connected set that leaves two nonadjacent neighbours of some vertex outside.
The minimum degree hypothesis supplies a third neighbour when the original pair must be
replaced. In the colouring argument the two vertices can receive the same colour.

In any preconnected graph, deleting `x` and a non-cut vertex `y` preserves preconnectedness
if some remaining vertex can reach every surviving neighbour of `x` in the remaining graph
(`SimpleGraph.Preconnected.preconnected_induce_compl_pair_of_forall_adj_reachable`).

## References

* R. L. Brooks, *On colouring the nodes of a network*, 1941.
* L. Lovász, *Three short proofs in graph theory*, J. Combin. Theory Ser. B 19 (1975), 269–271.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Deleting `x` and a non-cut vertex `y` preserves preconnectedness if, in the remaining
graph, a single vertex `u` can reach every surviving neighbour of `x`. -/
theorem Preconnected.preconnected_induce_compl_pair_of_forall_adj_reachable (hG : G.Preconnected)
    {x y : V} (hy : ¬G.IsCutVertex y) {u : ↥({x, y}ᶜ : Set V)}
    (h : ∀ z : ↥({x, y}ᶜ : Set V), G.Adj x z →
      (G.induce ({x, y}ᶜ : Set V)).Reachable u z) :
    (G.induce ({x, y}ᶜ : Set V)).Preconnected := by
  apply Connected.preconnected
  refine (connected_iff_exists_forall_reachable _).mpr ⟨u, fun z ↦ ?_⟩
  let t : Set V := {x, y}ᶜ
  by_contra hz
  -- An edge leaving the component of z while avoiding y must end at x.
  let C := (G.induce t).connectedComponentMk z
  have hzC : z ∈ C.supp := ConnectedComponent.connectedComponentMk_mem
  have hu : u.val ∉ Subtype.val '' C.supp := by
    intro hu
    obtain ⟨_, he⟩ := ConnectedComponent.mem_image_val_supp_iff.mp hu
    exact hz (ConnectedComponent.eq.mp he)
  obtain ⟨v, hv, w, hw, hwy, hvw⟩ :=
    (hG z u).exists_adj_of_not_isCutVertex (s := Subtype.val '' C.supp) hy
      (Set.mem_image_of_mem _ hzC) hu (fun e ↦ u.property (by simp [e]))
  by_cases hwx : w = x
  · subst w
    obtain ⟨a, ha, rfl⟩ := hv
    exact hz ((h a hvw.symm).trans (C.reachable_of_mem_supp ha hzC))
  exact hw (ConnectedComponent.mem_image_val_supp_of_adj hv hvw (by simp [t, hwx, hwy]))

-- A connected set leaving two distinct nonadjacent neighbours of some vertex outside.
private def LeavesPair (G : SimpleGraph V) (s : Set V) : Prop :=
  (G.induce s).Connected ∧
    ∃ u v w, u ∉ s ∧ w ∉ s ∧ G.Adj v u ∧ G.Adj v w ∧ ¬G.Adj u w ∧ u ≠ w

-- For a maximal such set, every vertex left over besides the pair is adjacent to both
-- ends of the pair and to no vertex of the set.
private theorem Preconnected.exists_pair_of_maximal (hG : G.Preconnected)
    {s : Set V} (hcut : ∀ v ∉ s, ¬G.IsCutVertex v) (hm : Maximal (LeavesPair G) s) :
    ∃ u v w, u ∉ s ∧ w ∉ s ∧ G.Adj v u ∧ G.Adj v w ∧ ¬G.Adj u w ∧ u ≠ w ∧
      (∃ y ∈ s, G.Adj u y) ∧
      ∀ x ∉ s, x ≠ u → x ≠ w → (∀ y ∈ s, ¬G.Adj x y) ∧ G.Adj u x ∧ G.Adj w x := by
  obtain ⟨⟨hs, u, v, w, hu, hw, hvu, hvw, h, hne⟩, hmax⟩ := hm
  -- Each edge leaving s ends at one of the two vertices of every eligible pair outside s.
  have boundary {a b c y z : V} (ha : a ∉ s) (hc : c ∉ s) (hba : G.Adj b a)
      (hbc : G.Adj b c) (hac : ¬G.Adj a c) (hne : a ≠ c)
      (hy : y ∈ s) (hz : z ∉ s) (hyz : G.Adj y z) : z = a ∨ z = c := by
    by_contra! hn
    have hc' := G.connected_induce_union hs.preconnected Preconnected.of_subsingleton
      hy (Set.mem_singleton z) hyz
    exact hz (hmax (y := s ∪ {z}) ⟨hc', a, b, c, by simp [ha, hn.1.symm],
      by simp [hc, hn.2.symm], hba, hbc, hac, hne⟩ Set.subset_union_left (by simp))
  have edge (i j : V) := boundary (y := i) (z := j) hu hw hvu hvw h hne
  obtain ⟨⟨r, hr⟩⟩ := hs.nonempty
  -- Avoiding a forces b to touch s. If some outside x missed a, leaving the set
  -- of such vertices while avoiding b would give another eligible pair missing b.
  have side {a b : V} (ha : a ∉ s) (hb : b ∉ s) (hab : a ≠ b)
      (he : ∀ i j, i ∈ s → j ∉ s → G.Adj i j → j = a ∨ j = b) :
      (∃ y ∈ s, G.Adj b y) ∧ ∀ x ∉ s, x ≠ a → x ≠ b → G.Adj a x := by
    obtain ⟨t, ht, z, hz, hza, htz⟩ :=
      (hG r b).exists_adj_of_not_isCutVertex (hcut a ha) hr hb hab.symm
    have hzb := (he t z ht hz htz).resolve_left hza
    subst z
    refine ⟨⟨t, ht, htz.symm⟩, ?_⟩
    intro x hx hxa hxb
    by_contra hn
    let d := {i | i ∉ s ∧ i ≠ a ∧ i ≠ b ∧ ¬G.Adj a i}
    obtain ⟨i, ⟨hi, hia, hib, hai⟩, j, hj, hjb, hij⟩ :=
      (hG x a).exists_adj_of_not_isCutVertex (s := d) (hcut b hb) ⟨hx, hxa, hxb, hn⟩
        (by simp [d]) hab
    have hjs : j ∉ s := fun hj' ↦ (he j i hj' hi hij.symm).elim hia hib
    have haj : G.Adj a j := by
      by_contra h'
      exact hj ⟨hjs, G.ne_of_adj_of_not_adj hij.symm hai, hjb, h'⟩
    exact (boundary ha hi haj.symm hij.symm hai hia.symm ht hb htz).elim hab.symm hib.symm
  obtain ⟨-, hu'⟩ := side hu hw hne edge
  obtain ⟨hy, hw'⟩ := side hw hu hne.symm fun i j hi hj hij ↦ (edge i j hi hj hij).symm
  exact ⟨u, v, w, hu, hw, hvu, hvw, h, hne, hy, fun x hx hxu hxw ↦
    ⟨fun i hi hxi ↦ (edge i x hi hx hxi.symm).elim hxu hxw,
      hu' x hx hxu hxw, hw' x hx hxw hxu⟩⟩

/-- In a finite preconnected graph without cut vertices, of minimum degree at least three
and not complete, some vertex has distinct nonadjacent neighbours whose simultaneous deletion
preserves preconnectedness. -/
theorem Preconnected.exists_adj_adj_not_adj_ne_preconnected_induce_compl_pair
    [Fintype V] [DecidableRel G.Adj] (hG : G.Preconnected) (htop : G ≠ ⊤)
    (hcut : ∀ v, ¬G.IsCutVertex v) (hd : 3 ≤ G.minDegree) :
    ∃ u v w, G.Adj v u ∧ G.Adj v w ∧ ¬G.Adj u w ∧ u ≠ w ∧
      (G.induce ({u, w}ᶜ : Set V)).Preconnected := by
  obtain ⟨s, hs⟩ := (Set.toFinite {s | LeavesPair G s}).exists_maximal (by
    obtain ⟨u, v, w, hu, hw, h, hne⟩ := hG.exists_adj_adj_not_adj_ne htop
    exact ⟨{v}, Connected.of_subsingleton, u, v, w, hu.ne.symm, hw.ne.symm, hu, hw, h, hne⟩)
  obtain ⟨u, v, w, hu, hw, hvu, hvw, h, hne, ⟨y, hy, huy⟩, hout⟩ :=
    hG.exists_pair_of_maximal (fun v _ ↦ hcut v) hs
  by_cases heq : s = ({u, w}ᶜ : Set V)
  · exact ⟨u, v, w, hvu, hvw, h, hne, heq ▸ hs.prop.1.preconnected⟩
  -- Replace u and w by a vertex x outside s and a neighbour y of u inside s.
  have hsub : s ⊆ ({u, w}ᶜ : Set V) := by grind
  obtain ⟨x, hx, hxs⟩ := Set.not_subset.mp (mt hsub.antisymm heq)
  obtain ⟨hdis, hux, hwx⟩ := hout x hxs (by grind) (by grind)
  refine ⟨x, u, y, hux, huy, hdis y hy, ne_of_mem_of_not_mem hy hxs |>.symm, ?_⟩
  have outside {a : V} (hxa : G.Adj x a) : a ∉ s := fun ha ↦ hdis a ha hxa
  -- A third neighbour of x still joins u to w after x and y are removed.
  have hcard : ({u, w} : Set V).ncard < (G.neighborSet x).ncard := by
    rw [Set.ncard_pair hne, ncard_neighborSet]
    exact hd.trans (G.minDegree_le_degree x)
  obtain ⟨z, hz, hzw⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hcard
  have hxz := (G.mem_neighborSet x z).mp hz
  have hzs := outside hxz
  obtain ⟨-, huz, hwz⟩ := hout z hzs (by grind) (by grind)
  let t : Set V := {x, y}ᶜ
  have hut : u ∈ t := by simp [t, hux.ne, huy.ne]
  have hwt : w ∈ t := by simp [t, hwx.ne, ne_of_mem_of_not_mem hy hw |>.symm]
  have hzt : z ∈ t := by simp [t, hxz.ne.symm, ne_of_mem_of_not_mem hy hzs |>.symm]
  have hr : (G.induce t).Reachable ⟨u, hut⟩ ⟨w, hwt⟩ :=
    Reachable.trans (v := ⟨z, hzt⟩) (induce_adj.mpr huz).reachable
      (induce_adj.mpr hwz.symm).reachable
  apply hG.preconnected_induce_compl_pair_of_forall_adj_reachable (hcut y) (u := ⟨u, hut⟩)
  rintro ⟨a, ha⟩ hxa
  by_cases hau : a = u
  · subst a
    exact .refl _
  by_cases haw : a = w
  · subst a
    exact hr
  exact (induce_adj.mpr (hout a (outside hxa) hau haw).2.1).reachable

end SimpleGraph
