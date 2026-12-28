/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.Combinatorics.SimpleGraph.Basic
public import TauCeti.Order.Partition.Setoid

import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Reachability and equivalence relations

The connected components of a graph are the classes of its reachability setoid.
Conversely, for a setoid `r`, `SimpleGraph.fromRel r` joins distinct vertices in the same class.
By `Setoid.fromRel_reachableSetoid` its connected components recover exactly the
original classes, including singletons.

On a finite vertex type the vertex sets of the components of `G` form the finite partition
`G.reachableSetoid.blocks`. Its parts are the vertex sets of the components
(`SimpleGraph.mem_parts_blocks_reachableSetoid_iff`), so there are as many as there are components
(`SimpleGraph.card_parts_blocks_reachableSetoid`).
-/

public section

open SimpleGraph

variable {V : Type*}

/-- The underlying relation of the reachability setoid is graph reachability. -/
theorem SimpleGraph.reachableSetoid_rel_eq (G : SimpleGraph V) :
    G.reachableSetoid.r = G.Reachable := (rfl)

-- Simplify pointwise so that `fromRel` still sees a setoid under edge-set membership.
/-- The reachability setoid relates two vertices exactly when they are connected. -/
@[simp] theorem SimpleGraph.reachableSetoid_apply (G : SimpleGraph V) (u v : V) :
    G.reachableSetoid u v ↔ G.Reachable u v := by
  rw [reachableSetoid_rel_eq]

/-- The reachability setoid has as many classes as the graph has connected components. -/
@[simp] theorem SimpleGraph.card_quotient_reachableSetoid (G : SimpleGraph V) :
    Nat.card (Quotient G.reachableSetoid) = Nat.card G.ConnectedComponent :=
  -- Both types unfold to `Quot G.Reachable`.
  (rfl)

/-- The empty graph has the discrete partition into components. -/
@[simp] theorem SimpleGraph.reachableSetoid_bot :
    (⊥ : SimpleGraph V).reachableSetoid = ⊥ := by
  ext
  simp

/-- All vertices of the complete graph are related by reachability. -/
@[simp] theorem SimpleGraph.reachableSetoid_top :
    (⊤ : SimpleGraph V).reachableSetoid = ⊤ := by
  ext
  simp

namespace SimpleGraph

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
      ConnectedComponent.mem_supp_connectedComponentMk_iff, reachableSetoid_apply]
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

-- Fire before `Setoid.card_parts_blocks`, which would count a quotient instead of the components.
/-- The partition of the vertices by reachability has as many parts as there are connected
components. -/
@[simp↓]
theorem card_parts_blocks_reachableSetoid :
    G.reachableSetoid.blocks.parts.card = Nat.card G.ConnectedComponent :=
  -- `ConnectedComponent` is by definition the quotient by reachability.
  Setoid.card_parts_blocks G.reachableSetoid

end Finite

end SimpleGraph

namespace Setoid

/-- Reachability in the graph of a setoid recovers the relation, including on the diagonal. -/
theorem fromRel_reachable (r : Setoid V) :
    (fromRel r).Reachable = r.r := by
  rw [← r.iseqv.stdSymm.fromEdgeSet_fromRel,
    reachable_fromEdgeSet_fromRel_eq_reflTransGen, Relation.reflTransGen_eq_self]

/-- Two vertices are connected in the graph of a setoid exactly when they are related. -/
@[simp] theorem fromRel_reachable_iff (r : Setoid V) {u v : V} :
    (fromRel r).Reachable u v ↔ r u v := by
  rw [fromRel_reachable]

/-- The partition into connected components of the graph of a setoid recovers the setoid. -/
@[simp↓] theorem fromRel_reachableSetoid (r : Setoid V) :
    (fromRel r).reachableSetoid = r := by
  rw [Setoid.eq_iff_rel_eq, reachableSetoid_rel_eq, fromRel_reachable]

end Setoid
