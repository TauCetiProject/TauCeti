/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.Order.Partition.Setoid

import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.Maps

/-!
# Splitting a graph along its connected components

For a fixed vertex `v ∈ s`, `SimpleGraph.connectedComponentSuppEquiv` identifies graphs
whose component at `v` has vertex set `s` with pairs consisting of a connected graph
on `s` and any graph on its complement. The identification works on arbitrary vertex
types, so in particular it can be used to count the graphs with a prescribed component.

Splitting along all components at once, `SimpleGraph.connectedComponentSuppPiEquiv` identifies
the graphs whose components have prescribed vertex sets `s i`, where the `s i` partition the
vertices, with the families of connected graphs, one on each `s i`.

On a finite vertex type the vertex sets of the components of `G` form the finite partition
`G.reachableSetoid.blocks`. Its parts are the vertex sets of the components
(`SimpleGraph.mem_parts_blocks_reachableSetoid_iff`), so there are as many as there are components
(`SimpleGraph.card_parts_blocks_reachableSetoid`).
-/

public section

namespace SimpleGraph

variable {V : Type*} {s : Set V}

/-- A graph whose component at `v` has prescribed vertex set `s` amounts to
a connected graph on `s` and an arbitrary graph on its complement. -/
def connectedComponentSuppEquiv {v : V} (hv : v ∈ s) :
    {G : SimpleGraph V // (G.connectedComponentMk v).supp = s} ≃
      {G : SimpleGraph s // G.Connected} × SimpleGraph ↥sᶜ where
  toFun G := (⟨G.val.induce s, by
    obtain ⟨G, rfl⟩ := G
    exact (G.connectedComponentMk v).maximal_connected_induce_supp.prop⟩, G.val.induce sᶜ)
  invFun p := ⟨p.1.val.spanningCoe ⊔ p.2.spanningCoe,
    p.1.property.preconnected.supp_connectedComponentMk_sup_spanningCoe p.2 disjoint_compl_right hv⟩
  left_inv G := Subtype.ext (by
    obtain ⟨G, rfl⟩ := G
    exact (G.connectedComponentMk v).spanningCoe_induce_sup_compl)
  right_inv p := Prod.ext
    (Subtype.ext (induce_spanningCoe_sup_of_disjoint _ _ disjoint_compl_right))
    ((congrArg (fun K : SimpleGraph V ↦ K.induce sᶜ)
      (sup_comm p.1.val.spanningCoe p.2.spanningCoe)).trans
        (induce_spanningCoe_sup_of_disjoint _ _ disjoint_compl_left))

/-- The first factor is the induced graph on the component. -/
@[simp] theorem connectedComponentSuppEquiv_apply_fst_coe {v : V} (hv : v ∈ s)
    (G : {G : SimpleGraph V // (G.connectedComponentMk v).supp = s}) :
    (connectedComponentSuppEquiv hv G).1.val = G.val.induce s := (rfl)

/-- The second factor is the induced graph on the complement. -/
@[simp] theorem connectedComponentSuppEquiv_apply_snd {v : V} (hv : v ∈ s)
    (G : {G : SimpleGraph V // (G.connectedComponentMk v).supp = s}) :
    (connectedComponentSuppEquiv hv G).2 = G.val.induce sᶜ := (rfl)

/-- The inverse puts both graphs on the ambient vertex type and takes their union. -/
@[simp] theorem connectedComponentSuppEquiv_symm_apply_coe {v : V} (hv : v ∈ s)
    (p : {G : SimpleGraph s // G.Connected} × SimpleGraph ↥sᶜ) :
    ((connectedComponentSuppEquiv hv).symm p).val = p.1.val.spanningCoe ⊔ p.2.spanningCoe :=
  (rfl)

section Family

variable {ι : Type*} {s : ι → Set V}

/-- If the vertex sets of some connected components of `G` cover all vertices, then `G` is the union
of the graphs induced on them. -/
theorem iSup_spanningCoe_induce_eq {G : SimpleGraph V} (hcover : ⋃ i, s i = Set.univ)
    (hs : ∀ i, ∃ C : G.ConnectedComponent, C.supp = s i) :
    ⨆ i, (G.induce (s i)).spanningCoe = G := by
  refine le_antisymm (iSup_le fun i ↦ G.spanningCoe_induce_le (s i)) fun v w h ↦ ?_
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcover.symm ▸ Set.mem_univ v)
  obtain ⟨C, hC⟩ := hs i
  rw [← hC] at hi
  refine iSup_adj.2 ⟨i, ?_⟩
  rw [← hC]
  exact C.adj_spanningCoe_toSimpleGraph.2 ⟨hi, h⟩

/-- In the union of graphs on pairwise disjoint vertex sets, the edges at a vertex of `s i` are
those of the graph on `s i`. -/
theorem iSup_spanningCoe_adj_iff (hdisj : Pairwise fun i j ↦ Disjoint (s i) (s j))
    (H : ∀ i, SimpleGraph (s i)) {i : ι} {v w : V} (hv : v ∈ s i) :
    (⨆ j, (H j).spanningCoe).Adj v w ↔ (H i).spanningCoe.Adj v w := by
  refine ⟨fun h ↦ ?_, fun h ↦ iSup_adj.2 ⟨i, h⟩⟩
  obtain ⟨j, hj⟩ := iSup_adj.1 h
  obtain rfl : i = j := by
    by_contra hij
    exact Set.disjoint_left.1 (hdisj hij) hv (Subgraph.mem_of_adj_spanningCoe _ hj)
  exact hj

/-- The union of graphs on pairwise disjoint vertex sets induces on each of these sets the graph
given there. -/
theorem induce_iSup_spanningCoe (hdisj : Pairwise fun i j ↦ Disjoint (s i) (s j))
    (H : ∀ i, SimpleGraph (s i)) (i : ι) : (⨆ j, (H j).spanningCoe).induce (s i) = H i := by
  ext v w
  rw [induce_adj, iSup_spanningCoe_adj_iff hdisj H v.property, ← induce_adj, induce_spanningCoe]

/-- In the union of connected graphs on pairwise disjoint vertex sets, each of these sets is the
vertex set of a connected component. -/
theorem exists_supp_iSup_spanningCoe_eq (hdisj : Pairwise fun i j ↦ Disjoint (s i) (s j))
    {H : ∀ i, SimpleGraph (s i)} (hH : ∀ i, (H i).Connected) (i : ι) :
    ∃ C : (⨆ j, (H j).spanningCoe).ConnectedComponent, C.supp = s i := by
  refine exists_supp_eq_iff.2 ⟨by rw [induce_iSup_spanningCoe hdisj]; exact hH i, ?_⟩
  intro v w h hv
  exact Subgraph.mem_of_adj_spanningCoe _ ((iSup_spanningCoe_adj_iff hdisj H hv).1 h).symm

/-- Let the sets `s i` partition the vertices. A graph for which each `s i` is the vertex set of a
connected component amounts to a family of connected graphs, one on each `s i`: the graph goes to
the family of its induced graphs, and a family to its union. -/
def connectedComponentSuppPiEquiv (hdisj : Pairwise fun i j ↦ Disjoint (s i) (s j))
    (hcover : ⋃ i, s i = Set.univ) :
    {G : SimpleGraph V // ∀ i, ∃ C : G.ConnectedComponent, C.supp = s i} ≃
      ∀ i, {H : SimpleGraph (s i) // H.Connected} where
  toFun G i := ⟨G.val.induce (s i), (exists_supp_eq_iff.1 (G.property i)).1⟩
  invFun H := ⟨⨆ i, (H i).val.spanningCoe,
    exists_supp_iSup_spanningCoe_eq hdisj fun i ↦ (H i).property⟩
  left_inv G := Subtype.ext (iSup_spanningCoe_induce_eq hcover G.property)
  right_inv _ := funext fun i ↦ Subtype.ext (induce_iSup_spanningCoe hdisj _ i)

/-- The `i`th member of the family is the graph induced on `s i`. -/
@[simp] theorem connectedComponentSuppPiEquiv_apply_coe
    (hdisj : Pairwise fun i j ↦ Disjoint (s i) (s j)) (hcover : ⋃ i, s i = Set.univ)
    (G : {G : SimpleGraph V // ∀ i, ∃ C : G.ConnectedComponent, C.supp = s i}) (i : ι) :
    (connectedComponentSuppPiEquiv hdisj hcover G i).val = G.val.induce (s i) :=
  (rfl)

/-- The inverse equivalence takes the union of the graphs of the family. -/
@[simp] theorem connectedComponentSuppPiEquiv_symm_apply_coe
    (hdisj : Pairwise fun i j ↦ Disjoint (s i) (s j)) (hcover : ⋃ i, s i = Set.univ)
    (H : ∀ i, {H : SimpleGraph (s i) // H.Connected}) :
    ((connectedComponentSuppPiEquiv hdisj hcover).symm H).val = ⨆ i, (H i).val.spanningCoe :=
  (rfl)

end Family

section Finite

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- The parts of the partition of the vertices by reachability are the vertex sets of the connected
components. -/
theorem mem_parts_blocks_reachableSetoid_iff {B : Finset V} :
    B ∈ G.reachableSetoid.blocks.parts ↔ ∃ C : G.ConnectedComponent, C.supp = (B : Set V) := by
  have hpart (v : V) :
      (G.reachableSetoid.blocks.part v : Set V) = (G.connectedComponentMk v).supp := by
    ext w
    rw [Finset.mem_coe, Setoid.mem_part_blocks,
      ConnectedComponent.mem_supp_connectedComponentMk_iff]
    -- Being related by `reachableSetoid` is by definition being reachable.
    exact Iff.rfl
  constructor
  · intro hB
    obtain ⟨v, hv⟩ := G.reachableSetoid.blocks.nonempty_of_mem_parts hB
    exact ⟨G.connectedComponentMk v, by rw [← hpart, Finpartition.part_eq_of_mem _ hB hv]⟩
  · rintro ⟨C, hC⟩
    obtain ⟨v, rfl⟩ := C.exists_rep
    obtain rfl := Finset.coe_injective ((hpart v).trans hC)
    exact G.reachableSetoid.blocks.part_mem.2 (Finset.mem_univ v)

/-- The partition of the vertices by reachability is `P` exactly when every part of `P` is the
vertex set of a connected component. -/
theorem blocks_reachableSetoid_eq_iff {P : Finpartition (Finset.univ : Finset V)} :
    G.reachableSetoid.blocks = P ↔
      ∀ B : P.parts, ∃ C : G.ConnectedComponent, C.supp = ((B : Finset V) : Set V) := by
  simp_rw [← mem_parts_blocks_reachableSetoid_iff]
  refine ⟨fun h B ↦ h ▸ B.property, fun h ↦ (Finpartition.ext_of_part fun v _ ↦ ?_).symm⟩
  have hv := Finset.mem_univ v
  exact (Finpartition.part_eq_of_mem _ (h ⟨_, P.part_mem.2 hv⟩) (P.mem_part hv)).symm

/-- The partition of the vertices by reachability has as many parts as there are connected
components. -/
theorem card_parts_blocks_reachableSetoid :
    G.reachableSetoid.blocks.parts.card = Nat.card G.ConnectedComponent :=
  -- `ConnectedComponent` is by definition the quotient by reachability.
  Setoid.card_parts_blocks G.reachableSetoid

end Finite

end SimpleGraph
