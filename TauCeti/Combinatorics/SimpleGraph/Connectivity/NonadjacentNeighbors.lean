/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Combinatorics.SimpleGraph.Ends.Defs
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Nonadjacent neighbours whose deletion leaves a connected graph

The structural lemma in Lovász's proof of Brooks' theorem finds a vertex with two nonadjacent
neighbours which can be deleted together without disconnecting the graph. If there is a pair
`{v, c}` whose removal disconnects the graph, choose neighbours of `v` in two different
components. In each component, choose a neighbour farthest from `c` in the graph without `v`.
These two choices can be deleted without disconnecting the graph.

## References

* L. Lovász, *Three short proofs in graph theory*, J. Combin. Theory Ser. B 19 (1975), 269–271.
-/

public section

namespace SimpleGraph

open Set

variable {V : Type*} {G : SimpleGraph V}

/-- If adding back a single deleted vertex `x` allows a walk out of a deletion component,
the component has a neighbour of `x`. -/
private theorem ComponentCompl.adj_of_walk_avoiding {K L : Set V} {C : G.ComponentCompl K}
    {u w x : V} (hu : u ∈ C) (hw : w ∉ C) (p : G.Walk u w)
    (hK : K ⊆ insert x L) (hp : ∀ z ∈ p.support, z ∉ L) : ∃ z ∈ C, G.Adj x z := by
  obtain ⟨d, hd, hdC, hd'C⟩ := p.exists_boundary_dart (C : Set V) hu hw
  have hdK : d.snd ∈ K := by
    by_contra h
    exact hd'C (C.mem_of_adj _ _ hdC h d.adj)
  have hd'x : d.snd = x := (mem_insert_iff.mp (hK hdK)).resolve_right
    (hp _ (p.dart_snd_mem_support_of_mem_darts hd))
  exact ⟨d.fst, hdC, hd'x ▸ d.adj.symm⟩

/-- A component obtained by deleting `K` is contained in any component obtained by deleting
`L` with which it shares a vertex, provided it avoids `L`. -/
private theorem ComponentCompl.subset_of_disjoint_of_mem {K L : Set V} {C : G.ComponentCompl K}
    {D : G.ComponentCompl L} {u : V} (huC : u ∈ C) (huD : u ∈ D)
    (hL : ∀ z ∈ C, z ∉ L) : (C : Set V) ⊆ D := by
  intro w hwC
  obtain ⟨p⟩ := ConnectedComponent.exact (huC.choose_spec.trans hwC.choose_spec.symm)
  let e : G.induce Kᶜ →g G := (Embedding.induce Kᶜ).toHom
  have hwalk : ∀ z ∈ (p.map e).support, z ∉ L := by
    intro z hz
    rw [Walk.support_map] at hz
    obtain ⟨z, hz', rfl⟩ := List.mem_map.mp hz
    exact hL z ⟨z.property, (ConnectedComponent.sound
      (p.reachable_of_mem_support p.start_mem_support hz')).symm.trans huC.choose_spec⟩
  exact ⟨hL w hwC, (ConnectedComponent.sound (reachable_induce_iff.mpr
    ⟨p.map e, hwalk⟩)).symm.trans huD.choose_spec⟩

/-- If deletion of `c` leaves a preconnected graph, every component formed by deleting
`v` and `c` has a neighbour of `v`. -/
private theorem ComponentCompl.exists_adj_of_pair {K : Set V} {v c : V} (hvc : v ≠ c)
    (h : (G.induce ({c}ᶜ : Set V)).Preconnected) (C : G.ComponentCompl K)
    (hK : K = {v, c}) : ∃ x ∈ C, G.Adj v x := by
  subst K
  obtain ⟨u, hu⟩ := C.nonempty
  have huc : u ≠ c := fun he ↦ C.notMem_of_mem hu (by simp [he])
  obtain ⟨p, hp⟩ := reachable_induce_iff.mp (h ⟨u, huc⟩ ⟨v, hvc⟩)
  exact C.adj_of_walk_avoiding hu (fun hv ↦ C.notMem_of_mem hv (mem_insert v _)) p
    (Subset.rfl : ({v, c} : Set V) ⊆ insert v {c}) hp

/-- If `w` and `c` are separated by deleting `v` and `x`, any shortest walk from `c` to
`w` in the graph with just `v` deleted visits `x` before reaching `w`. -/
private theorem dist_lt_dist_of_componentCompl {v : V} {c' x w' : ({v}ᶜ : Set V)}
    {D : G.ComponentCompl {v, (x : V)}} (hwD : (w' : V) ∈ D) (hcD : (c' : V) ∉ D)
    (hr : (G.induce ({v}ᶜ : Set V)).Reachable c' w') :
    (G.induce ({v}ᶜ : Set V)).dist c' x < (G.induce ({v}ᶜ : Set V)).dist c' w' := by
  classical
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  have hxp : x ∈ p.support := by
    by_contra h
    let e : G.induce ({v}ᶜ : Set V) →g G := (Embedding.induce ({v}ᶜ : Set V)).toHom
    have hall : ∀ a ∈ (p.map e).support, a ∈ ({v, (x : V)}ᶜ : Set V) := by
      intro a ha
      obtain ⟨a', ha', rfl⟩ := List.mem_map.mp (p.support_map e ▸ ha)
      have hav : (a' : V) ≠ v := a'.property
      have hax : (a' : V) ≠ x := fun he ↦ h (Subtype.ext he ▸ ha')
      have he : e a' = (a' : V) := rfl
      rw [he]
      simpa only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] using And.intro hav hax
    apply hcD
    obtain ⟨hwK, hwD'⟩ := ComponentCompl.mem_supp_iff.mp hwD
    have hcK := hall (c' : V) (p.map e).start_mem_support
    have hr' : (G.induce ({v, (x : V)}ᶜ : Set V)).Reachable ⟨c', hcK⟩ ⟨w', hwK⟩ :=
      reachable_induce_iff.mpr ⟨p.map e, hall⟩
    exact ⟨hcK, (ConnectedComponent.sound hr').trans hwD'⟩
  have hn : x ≠ w' := fun he ↦ D.notMem_of_mem hwD
    (mem_insert_of_mem _ (mem_singleton_iff.mpr (congrArg Subtype.val he).symm))
  have hlt := (dist_le (p.takeUntil x hxp)).trans_lt (p.length_takeUntil_lt_length hxp hn)
  exact hp ▸ hlt

/-- A farthest neighbour in a component of the double deletion can be removed while
leaving the graph with just `v` deleted preconnected. -/
private theorem exists_adj_and_preconnected_of_componentCompl [Finite V] {v c : V}
    (hvc : v ≠ c) (hDel : ∀ x : V, (G.induce ({x}ᶜ : Set V)).Preconnected)
    (C : G.ComponentCompl {v, c}) :
    ∃ x ∈ C, G.Adj v x ∧ (G.induce ({v, x}ᶜ : Set V)).Preconnected := by
  classical
  let := Fintype.ofFinite ({v}ᶜ : Set V)
  let H := G.induce ({v}ᶜ : Set V)
  let c' : ({v}ᶜ : Set V) := ⟨c, hvc.symm⟩
  let s : Finset ({v}ᶜ : Set V) := {x : ({v}ᶜ : Set V) | (x : V) ∈ C ∧ G.Adj v x}
  obtain ⟨u, hu, hvu⟩ := C.exists_adj_of_pair hvc (hDel c) rfl
  have hs : s.Nonempty := ⟨⟨u, hvu.ne'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hvu⟩⟩
  obtain ⟨x, hx, hmax⟩ := s.exists_max_image (H.dist c') hs
  obtain ⟨hxC, hvx⟩ : (x : V) ∈ C ∧ G.Adj v x := (Finset.mem_filter.mp hx).2
  have hxc : (x : V) ≠ c := fun he ↦ C.notMem_of_mem hxC (by simp [he])
  refine ⟨x, hxC, hvx, ?_⟩
  let c'' : ({v, (x : V)}ᶜ : Set V) := ⟨c, by simp [hvc.symm, hxc.symm]⟩
  suffices ∀ z, (G.induce ({v, (x : V)}ᶜ : Set V)).Reachable z c'' by
    exact fun z w ↦ (this z).trans (this w).symm
  intro z
  by_contra hz
  let D : G.ComponentCompl {v, (x : V)} := G.componentComplMk z.property
  have hcD : c ∉ D := fun h ↦ hz (ConnectedComponent.exact h.choose_spec.symm)
  obtain ⟨d, hdD, hxd⟩ := D.exists_adj_of_pair hvx.ne' (hDel v) (Set.pair_comm _ _)
  have hdC := C.mem_of_adj _ _ hxC (by
    intro hd
    rcases (Set.mem_insert_iff.mp hd) with he | he
    · exact D.notMem_of_mem hdD (by simp [he])
    · exact hcD (he ▸ hdD)) hxd
  obtain ⟨w, hwD, hvw⟩ := D.exists_adj_of_pair hvx.ne (hDel x) rfl
  have hwC := ComponentCompl.subset_of_disjoint_of_mem hdD hdC (fun a ha ↦ by
    intro h
    rcases Set.mem_insert_iff.mp h with he | he
    · exact D.notMem_of_mem ha (by simp [he])
    · exact hcD (he ▸ ha)) hwD
  let w' : ({v}ᶜ : Set V) := ⟨w, hvw.ne'⟩
  exact (dist_lt_dist_of_componentCompl hwD hcD ((hDel v) c' w')).not_ge
    (hmax w' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwC, hvw⟩))

/-- Two singleton deletions in the graph without `v` can be combined when the deleted
vertices are in distinct components after removing `v` and `c`. -/
private theorem reachable_induce_compl_triple {v a b : V} {c z : ({v, a, b}ᶜ : Set V)}
    {C D : G.ComponentCompl {v, (c : V)}} (hCD : C ≠ D) (haC : a ∈ C) (hbD : b ∈ D)
    (ha : (G.induce ({v, a}ᶜ : Set V)).Preconnected)
    (hb : (G.induce ({v, b}ᶜ : Set V)).Preconnected) :
    (G.induce ({v, a, b}ᶜ : Set V)).Reachable z c := by
  classical
  by_contra hz
  let E : G.ComponentCompl {v, a, b} := G.componentComplMk z.property
  have hzE : (z : V) ∈ E := ⟨z.property, rfl⟩
  have hcE : (c : V) ∉ E := fun h ↦ hz (ConnectedComponent.exact h.choose_spec.symm)
  have havoid {u : V} (hu : u ∈ E) : u ∉ ({v, (c : V)} : Set V) := by
    intro h
    rcases Set.mem_insert_iff.mp h with rfl | h
    · exact E.notMem_of_mem hu (mem_insert _ _)
    · have : u = (c : V) := h
      exact hcE (this ▸ hu)
  have h₁ : ({v, b} : Set V) ⊆ {v, a, b} := by
    simp [insert_subset_iff]
  have h₂ : ({v, a} : Set V) ⊆ {v, a, b} := by
    simp [insert_subset_iff]
  obtain ⟨p, hp⟩ := reachable_induce_iff.mp (hb
    ⟨z, fun h ↦ z.property (h₁ h)⟩ ⟨c, fun h ↦ c.property (h₁ h)⟩)
  obtain ⟨a', ha'E, haa'⟩ := E.adj_of_walk_avoiding hzE hcE p
    (show ({v, a, b} : Set V) ⊆ insert a {v, b} by rw [insert_comm v a]) hp
  obtain ⟨q, hq⟩ := reachable_induce_iff.mp (ha
    ⟨z, fun h ↦ z.property (h₂ h)⟩ ⟨c, fun h ↦ c.property (h₂ h)⟩)
  obtain ⟨b', hb'E, hbb'⟩ := E.adj_of_walk_avoiding hzE hcE q
    (show ({v, a, b} : Set V) ⊆ insert b {v, a} by simp [insert_subset_iff]) hq
  have ha'C := C.mem_of_adj _ _ haC (havoid ha'E) haa'
  have hb'D := D.mem_of_adj _ _ hbD (havoid hb'E) hbb'
  exact (Set.disjoint_left.mp (ComponentCompl.pairwise_disjoint hCD))
    (ComponentCompl.subset_of_disjoint_of_mem ha'E ha'C (fun _ ↦ havoid) hb'E) hb'D

/-- If every vertex deletion leaves a preconnected graph, a pair whose deletion disconnects
the graph supplies two nonadjacent neighbours that can be deleted together. -/
private theorem exists_neighbors_of_not_preconnected_induce_compl_pair [Finite V] {v c : V}
    (hDel : ∀ x : V, (G.induce ({x}ᶜ : Set V)).Preconnected)
    (hn : ¬ (G.induce ({v, c}ᶜ : Set V)).Preconnected)
    (hthird : ∀ a b : V, ∃ w, G.Adj v w ∧ w ≠ a ∧ w ≠ b) :
    ∃ a b, G.Adj v a ∧ G.Adj v b ∧ a ≠ b ∧ ¬ G.Adj a b ∧
      (G.induce ({a, b}ᶜ : Set V)).Preconnected := by
  classical
  have hvc : v ≠ c := by
    rintro rfl
    apply hn
    have he : ({v, v} : Set V) = {v} := insert_eq_of_mem (mem_singleton v)
    rw [he]
    exact hDel v
  obtain ⟨x, y, hxy⟩ : ∃ x y : ({v, c}ᶜ : Set V), ¬ (G.induce ({v, c}ᶜ : Set V)).Reachable x y := by
    simpa only [Preconnected, not_forall] using hn
  let C : G.ComponentCompl {v, c} := G.componentComplMk x.property
  let D : G.ComponentCompl {v, c} := G.componentComplMk y.property
  have hCD : C ≠ D := fun h ↦ hxy (ConnectedComponent.exact h)
  obtain ⟨a, haC, hva, ha⟩ := exists_adj_and_preconnected_of_componentCompl hvc hDel C
  obtain ⟨b, hbD, hvb, hb⟩ := exists_adj_and_preconnected_of_componentCompl hvc hDel D
  have hab : a ≠ b := fun h ↦
    (Set.disjoint_left.mp (ComponentCompl.pairwise_disjoint hCD)) haC (h ▸ hbD)
  have hnab : ¬ G.Adj a b := fun h ↦
    (Set.disjoint_left.mp (ComponentCompl.pairwise_disjoint hCD))
      (C.mem_of_adj a b haC (D.notMem_of_mem hbD) h) hbD
  refine ⟨a, b, hva, hvb, hab, hnab, ?_⟩
  obtain ⟨w, hvw, hwa, hwb⟩ := hthird a b
  let c' : ({v, a, b}ᶜ : Set V) := ⟨c, by
    have hac := C.notMem_of_mem haC
    have hbc := D.notMem_of_mem hbD
    simp only [mem_insert_iff, mem_singleton_iff, not_or, mem_compl_iff] at hac hbc ⊢
    exact ⟨hvc.symm, Ne.symm hac.2, Ne.symm hbc.2⟩⟩
  have hreach (z : ({v, a, b}ᶜ : Set V)) :
      (G.induce ({v, a, b}ᶜ : Set V)).Reachable z c' :=
    reachable_induce_compl_triple hCD haC hbD ha hb
  let v' : ({a, b}ᶜ : Set V) := ⟨v, by simp [hva.ne, hvb.ne]⟩
  have hall (z : ({a, b}ᶜ : Set V)) : (G.induce ({a, b}ᶜ : Set V)).Reachable z v' := by
    by_cases hzv : (z : V) = v
    · have hz : z = v' := Subtype.ext hzv
      exact hz ▸ Reachable.refl _
    · let w' : ({v, a, b}ᶜ : Set V) := ⟨w, by simp [hvw.ne', hwa, hwb]⟩
      have hz : (z : V) ∈ ({v, a, b}ᶜ : Set V) := by
        simp only [mem_insert_iff, mem_singleton_iff, mem_compl_iff, not_or] at ⊢
        exact ⟨hzv, by simpa only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
          using z.property⟩
      have he : (G.induce ({a, b}ᶜ : Set V)).Adj v' ⟨w, by simp [hwa, hwb]⟩ := hvw
      let e := G.induceHomOfLE (s := ({v, a, b}ᶜ : Set V)) (s' := ({a, b}ᶜ : Set V))
        (compl_subset_compl.mpr (subset_insert v {a, b}))
      exact ((hreach ⟨z, hz⟩).trans (hreach w').symm |>.map e.toHom).trans he.symm.reachable
  exact fun z z' ↦ (hall z).trans (hall z').symm

/-- A preconnected graph that is not complete contains an induced path on three vertices. -/
theorem Preconnected.exists_adj_adj_not_adj_ne (hG : G.Preconnected) (hnt : G ≠ ⊤) :
    ∃ v a b, G.Adj v a ∧ G.Adj v b ∧ ¬ G.Adj a b ∧ a ≠ b := by
  obtain ⟨u, w, huw, hn⟩ := ne_top_iff_exists_not_adj.mp hnt
  have hr := hG u w
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  obtain ⟨a, v, b, hav, hvb, hnab, hab⟩ :=
    p.exists_adj_adj_not_adj_ne hp (hr.one_lt_dist_of_ne_of_not_adj huw hn)
  exact ⟨v, a, b, hav.symm, hvb, hnab, hab⟩

/-- **Lovász's structural lemma.** A noncomplete, 2-vertex-connected finite graph with minimum
degree at least three has a vertex with two nonadjacent neighbours whose simultaneous deletion
leaves a preconnected graph. -/
theorem IsVertexConnected.exists_adj_adj_not_adj_preconnected_induce_compl_pair
    [Finite V] (hG : G.IsVertexConnected 2) (hnt : G ≠ ⊤)
    (hdeg : ∀ x, 3 ≤ (G.neighborSet x).ncard) :
    ∃ v a b, G.Adj v a ∧ G.Adj v b ∧ a ≠ b ∧ ¬ G.Adj a b ∧
      (G.induce ({a, b}ᶜ : Set V)).Preconnected := by
  classical
  have hDel (x : V) : (G.induce ({x}ᶜ : Set V)).Preconnected :=
    (isVertexConnected_iff.mp hG).2 (by simp)
  by_cases h : ∀ a b : V, (G.induce ({a, b}ᶜ : Set V)).Preconnected
  · obtain ⟨v, a, b, hva, hvb, hnab, hab⟩ :=
      (hG.preconnected (by decide)).exists_adj_adj_not_adj_ne hnt
    exact ⟨v, a, b, hva, hvb, hab, hnab, h a b⟩
  · push Not at h
    obtain ⟨v, c, hvc⟩ := h
    refine ⟨v, exists_neighbors_of_not_preconnected_induce_compl_pair hDel hvc ?_⟩
    intro a b
    let := Fintype.ofFinite V
    have hcard : Finset.card ({a, b} : Finset V) < Finset.card (G.neighborFinset v) := by
      have hle : Finset.card ({a, b} : Finset V) ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
      rw [card_neighborFinset_eq_degree]
      exact hle.trans_lt (Nat.lt_of_succ_le (by simpa only [ncard_neighborSet] using hdeg v))
    obtain ⟨w, hw, hw'⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    exact ⟨w, by simpa using hw, by simpa using hw'⟩

end SimpleGraph
