/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

import Mathlib.SetTheory.Cardinal.NatCard
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Component counts, graph isomorphisms and isolated vertices

Mathlib's `SimpleGraph.oddComponents` is the set of connected components of odd size. An
isomorphism of graphs matches up their connected components together with their supports, so it
preserves the number of odd components. This is how a count of odd components, such as the one in
Tutte's condition, is transported between a graph built by deleting vertices and an isomorphic
copy of it.

An isolated vertex is a component of its own, of size one. So when a graph is embedded into
another one whose only vertex outside the image is isolated, the larger graph has exactly one
more odd component. This compares the odd components left by deleting a set of vertices with
those left when one of the deleted vertices is put back without its edges.

The component of a vertex has at least two vertices exactly when the vertex is not isolated, so the
components of a finite graph are the nontrivial ones together with the isolated vertices. A
connected graph has two vertices exactly when every degree is one, that is when it is a single
edge.

## Main results

* `SimpleGraph.Iso.ncard_oddComponents_eq`: isomorphic graphs have the same number of odd
  components.
* `SimpleGraph.Embedding.encard_oddComponents_add_one_eq`: adding an isolated vertex adds one odd
  component.
* `SimpleGraph.nontrivial_supp_connectedComponentMk_iff`: the component of a vertex is nontrivial
  exactly when the vertex lies in the support of the graph.
* `SimpleGraph.natCard_connectedComponent_add_ncard_support`: the components number the nontrivial
  ones plus the vertices outside the support.
* `SimpleGraph.Connected.isRegularOfDegree_one_iff`: a connected graph is regular of degree one
  exactly when it has two vertices.
-/

public section

open Set

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}

/-- Isomorphic graphs have the same number of odd components. -/
theorem Iso.ncard_oddComponents_eq (φ : G ≃g G') :
    G.oddComponents.ncard = G'.oddComponents.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  refine Nat.card_congr (φ.connectedComponentEquiv.subtypeEquiv fun C ↦ ?_)
  simp only [oddComponents, mem_ofPred_eq, ← Nat.card_coe_set_eq,
    Nat.card_congr (ConnectedComponent.isoEquivSupp φ C)]

/-- If a graph embedding `f : G ↪g G'` misses only the vertex `w`, and `w` is isolated in `G'`,
then every vertex of `G'` reachable from `f v` is the image of a vertex reachable from `v`. -/
private lemma Embedding.exists_reachable_of_reachable (f : G ↪g G') {w : W}
    (hw : ∀ x, ¬G'.Adj w x) (hf : ∀ x, x ∈ range f ↔ x ≠ w) {v : V} {x : W}
    (h : G'.Reachable (f v) x) : ∃ y, G.Reachable v y ∧ f y = x := by
  classical
  -- `g` remembers, for each vertex of `G'` other than `w`, the component of `G` it comes from.
  -- It is constant along the edges of `G'`, none of which meets `w`.
  let g : W → Option G.ConnectedComponent :=
    fun x ↦ (Function.partialInv f x).map G.connectedComponentMk
  have hg (v : V) : g (f v) = some (G.connectedComponentMk v) := by
    simp [g, Function.partialInv_left f.injective]
  have hgx := h.apply_eq_apply (f := g) fun x y hxy ↦ by
    obtain ⟨v, rfl⟩ := (hf x).2 fun h ↦ hw y (h ▸ hxy)
    obtain ⟨v', rfl⟩ := (hf y).2 fun h ↦ hw _ (h ▸ hxy.symm)
    rw [hg, hg, ConnectedComponent.connectedComponentMk_eq_of_adj (f.map_adj_iff.mp hxy)]
  obtain ⟨y, rfl⟩ := (hf x).2 fun hxw ↦ not_reachable_of_neighborSet_right_eq_empty
    ((hf _).1 ⟨v, rfl⟩) (eq_empty_of_forall_notMem hw) (hxw ▸ h)
  rw [hg, hg, Option.some_inj] at hgx
  exact ⟨y, ConnectedComponent.exact hgx, rfl⟩

/-- If a graph embedding `f : G ↪g G'` misses only the vertex `w`, and `w` is isolated in `G'`,
then `G'` has exactly one odd component more than `G`, namely the one with vertex set `{w}`. The
count is in `ℕ∞`, so no finiteness is needed. -/
theorem Embedding.encard_oddComponents_add_one_eq (f : G ↪g G') {w : W}
    (hw : ∀ x, ¬G'.Adj w x) (hf : ∀ x, x ∈ range f ↔ x ≠ w) :
    G.oddComponents.encard + 1 = G'.oddComponents.encard := by
  have hiso : G'.neighborSet w = ∅ := eq_empty_of_forall_notMem hw
  have hmk (v : V) : G'.connectedComponentMk (f v) = (G.connectedComponentMk v).map f.toHom :=
    (ConnectedComponent.map_mk f.toHom v).symm
  have hne (v : V) : (G.connectedComponentMk v).map f.toHom ≠ G'.connectedComponentMk w := by
    rw [← hmk]
    exact fun h ↦ not_reachable_of_neighborSet_right_eq_empty ((hf _).1 ⟨v, rfl⟩) hiso
      (ConnectedComponent.exact h)
  -- The component of `f v` is the image of the component of `v`, and that of `w` is `{w}`.
  have hsupp (c : G.ConnectedComponent) : (c.map f.toHom).supp = f '' c.supp := by
    induction c using ConnectedComponent.ind with | h v =>
    ext x
    simp only [ConnectedComponent.mem_supp_iff, mem_image, ← hmk]
    refine ⟨fun h ↦ ?_, fun ⟨y, hy, hyx⟩ ↦ hyx ▸ ?_⟩
    · obtain ⟨y, hy, rfl⟩ := f.exists_reachable_of_reachable hw hf (ConnectedComponent.exact h).symm
      exact ⟨y, (ConnectedComponent.sound hy).symm, rfl⟩
    · rw [hmk, hy, ← hmk]
  have hsuppw : (G'.connectedComponentMk w).supp = {w} := by
    ext x
    refine ⟨fun h ↦ ?_, fun h ↦ (mem_singleton_iff.mp h) ▸ rfl⟩
    by_contra hxw
    exact not_reachable_of_neighborSet_left_eq_empty (Ne.symm hxw) hiso
      (ConnectedComponent.exact h).symm
  have hinj : Function.Injective (ConnectedComponent.map f.toHom) := by
    intro c d hcd
    induction c using ConnectedComponent.ind with | h v =>
    induction d using ConnectedComponent.ind with | h v' =>
    rw [← hmk, ← hmk] at hcd
    obtain ⟨y, hy, hyv⟩ := f.exists_reachable_of_reachable hw hf (ConnectedComponent.exact hcd)
    obtain rfl := f.injective hyv
    exact ConnectedComponent.sound hy
  have hodd : G'.oddComponents =
      insert (G'.connectedComponentMk w) (ConnectedComponent.map f.toHom '' G.oddComponents) := by
    ext c
    induction c using ConnectedComponent.ind with | h x =>
    by_cases hxw : x = w
    · subst hxw
      simp [hsuppw]
    · obtain ⟨v, rfl⟩ := (hf x).2 hxw
      simp only [mem_insert_iff, hmk, hne, false_or, mem_image, hinj.eq_iff, exists_eq_right,
        mem_ofPred_eq, hsupp, ncard_image_of_injective _ f.injective]
  rw [hodd, encard_insert_of_notMem, hinj.encard_image]
  rintro ⟨c, -, hc⟩
  induction c using ConnectedComponent.ind with | h v =>
  exact hne v hc

/-! ### Nontrivial components and isolated vertices -/

/-- The connected component of `v` has at least two vertices exactly when `v` has a neighbour. -/
@[simp]
theorem nontrivial_supp_connectedComponentMk_iff {v : V} :
    (G.connectedComponentMk v).supp.Nontrivial ↔ v ∈ G.support := by
  refine ⟨fun h ↦ ?_, fun ⟨w, hw⟩ ↦
    ⟨v, rfl, w, (ConnectedComponent.connectedComponentMk_eq_of_adj hw).symm, hw.ne⟩⟩
  have : Nontrivial (G.connectedComponentMk v) := h.coe_sort
  obtain ⟨w, hw⟩ := (G.connectedComponentMk v).exists_adj_toSimpleGraph ⟨v, rfl⟩
  exact ⟨w, hw⟩

/-- In a finite graph the connected components are the nontrivial ones, with at least two
vertices, together with one for each vertex outside the support. -/
theorem natCard_connectedComponent_add_ncard_support [Finite V] (G : SimpleGraph V) :
    Nat.card G.ConnectedComponent + G.support.ncard =
      Nat.card {C : G.ConnectedComponent // C.supp.Nontrivial} + Nat.card V := by
  have hiso : Nat.card {C : G.ConnectedComponent // ¬ C.supp.Nontrivial} = G.supportᶜ.ncard := by
    rw [← Nat.card_coe_set_eq]
    refine (Nat.card_congr (Equiv.ofBijective
      (fun v : (G.supportᶜ : Set V) ↦ ⟨G.connectedComponentMk v,
        mt nontrivial_supp_connectedComponentMk_iff.mp v.property⟩) ⟨fun v w h ↦ ?_, ?_⟩)).symm
    · have hv := not_nontrivial_iff.mp (mt nontrivial_supp_connectedComponentMk_iff.mp w.property)
      exact Subtype.ext (hv (congrArg Subtype.val h) rfl)
    · rintro ⟨C, hC⟩
      induction C using ConnectedComponent.ind with | h v =>
      exact ⟨⟨v, mt nontrivial_supp_connectedComponentMk_iff.mpr hC⟩, rfl⟩
  classical
  rw [← Nat.card_congr (Equiv.sumCompl fun C : G.ConnectedComponent ↦ C.supp.Nontrivial),
    Nat.card_sum, hiso, add_assoc, add_comm G.supportᶜ.ncard, ncard_add_ncard_compl]

/-- A connected graph is regular of degree one exactly when it has two vertices. -/
theorem Connected.isRegularOfDegree_one_iff [G.LocallyFinite] (hG : G.Connected) :
    G.IsRegularOfDegree 1 ↔ Nat.card V = 2 := by
  constructor
  · intro h
    obtain ⟨v⟩ := hG.nonempty
    obtain ⟨w, hvw, hw⟩ := degree_eq_one_iff_existsUnique_adj.mp (h v)
    obtain ⟨v', -, hv'⟩ := degree_eq_one_iff_existsUnique_adj.mp (h w)
    -- The edge `vw` is closed under adjacency, so it contains every vertex.
    have huniv : ({v, w} : Set V) = univ := eq_univ_of_forall fun x ↦
      (hG.preconnected v x).imp_of_adj (p := (· ∈ ({v, w} : Set V))) (by
        rintro a b hab (rfl | rfl)
        · exact .inr (hw b hab)
        · exact .inl ((hv' b hab).trans (hv' v hvw.symm).symm)) (.inl rfl)
    rw [← ncard_univ, ← huniv, ncard_pair hvw.ne]
  · intro h v
    have : Finite V := Nat.finite_of_card_ne_zero (by omega)
    have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    have h1 := (G.degree_pos_iff_exists_adj v).mpr (hG.preconnected.exists_adj_of_nontrivial v)
    have h2 := ncard_lt_card (s := G.neighborSet v) fun hv ↦
      G.irrefl ((G.mem_neighborSet v v).mp (hv ▸ mem_univ v))
    rw [ncard_neighborSet, h] at h2
    omega

end SimpleGraph
