/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.Combinatorics.SimpleGraph.Basic

/-!
# Reachability and equivalence relations

The connected components of a graph are the classes of its reachability setoid.
Conversely, for a setoid `r`, `SimpleGraph.fromRel r` joins distinct vertices in the same class.
By `Setoid.fromRel_reachableSetoid` its connected components recover exactly the
original classes, including singletons.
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
