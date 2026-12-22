/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Delete
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Trace
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Maps
public import TauCeti.Combinatorics.SimpleGraph.Paths
public import TauCeti.Combinatorics.Graph.Simple

/-!
# Walks in graphs constructed from simple graphs

This file identifies Mathlib's vertex-based walks in a simple graph `H` with the edge-labelled
walks in `Graph.ofSimpleGraph H`.  In the latter graph, the edge joining `x` and `y` is the
unordered pair `s(x, y)`, so no edge choice is lost in either direction.

The two conversions preserve length, vertex support, edge lists, concatenation, reversal,
trails, paths, cycles, and internal vertex-disjointness. Their equivalence also identifies the
two reachability predicates, providing the basic bridge through which simple-graph connectivity
results can be used for multigraph walks. Edge-disjointness follows directly from preservation of
the edge lists.

In the other direction, reachability by edge-labelled walks in a multigraph `G` agrees with
reachability in its underlying simple graph `G.toSimpleGraph`. A walk in the underlying simple
graph can be lifted to the multigraph by choosing one actual edge for each adjacency; this lift
preserves the vertex sequence and hence the path predicate.

For any subgraph `S : H.Subgraph`, ambient simple-graph walks `p : H.Walk x y` with
`p.toSubgraph ≤ S` transfer to walks in `S.toGraph` via `SimpleGraph.Subgraph.walkToGraph`,
yielding a bijection `SimpleGraph.Subgraph.walkToGraphEquiv` when `x ∈ S.verts` and identifying
reachability in `S.toGraph` with reachability in `S.coe`
(`SimpleGraph.Subgraph.reachable_toGraph_iff`).
-/

public section

open scoped Graph Sym2

universe u

namespace SimpleGraph

variable {α : Type u} {H : SimpleGraph α} {x y z : α}

namespace Walk

/-- Regard a simple-graph walk as an edge-labelled walk in `Graph.ofSimpleGraph H`. -/
def toGraph : {x y : α} → H.Walk x y → (Graph.ofSimpleGraph H).Walk x y
  | _, _, .nil => .nil
  | x, _, .cons (v := y) h p =>
      .cons s(x, y) (by simp [Graph.ofSimpleGraph_isLink, h]) p.toGraph

@[simp]
theorem toGraph_nil : (nil : H.Walk x x).toGraph = .nil := (rfl)

@[simp]
theorem toGraph_cons (h : H.Adj x y) (p : H.Walk y z) :
    (cons h p).toGraph = .cons s(x, y) (by simp [Graph.ofSimpleGraph_isLink, h]) p.toGraph :=
  (rfl)

@[simp]
theorem length_toGraph (p : H.Walk x y) : p.toGraph.length = p.length := by
  induction p <;> simp_all

@[simp]
theorem support_toGraph (p : H.Walk x y) : p.toGraph.support = p.support := by
  induction p <;> simp_all

@[simp]
theorem edges_toGraph (p : H.Walk x y) : p.toGraph.edges = p.edges := by
  induction p <;> simp_all

@[simp]
theorem toGraph_append (p : H.Walk x y) (q : H.Walk y z) :
    (p.append q).toGraph = p.toGraph.append q.toGraph := by
  induction p <;> simp_all

@[simp]
theorem toGraph_reverse (p : H.Walk x y) : p.reverse.toGraph = p.toGraph.reverse := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih, Graph.IsLink.toWalk_eq_cons, Sym2.eq_swap]

end Walk

end SimpleGraph

namespace Graph.Walk

variable {α : Type u} {H : SimpleGraph α} {x y z : α}

/-- Forget the redundant edge labels of a walk in `Graph.ofSimpleGraph H`. -/
def toSimpleGraph : {x y : α} → (Graph.ofSimpleGraph H).Walk x y → H.Walk x y
  | _, _, .nil => .nil
  | _, _, .cons e h p => .cons (by
      rw [Graph.ofSimpleGraph_isLink] at h
      exact H.mem_edgeSet.mp (h.1 ▸ h.2)) p.toSimpleGraph

@[simp]
theorem toSimpleGraph_nil :
    (nil : (Graph.ofSimpleGraph H).Walk x x).toSimpleGraph = .nil := (rfl)

@[simp]
theorem toSimpleGraph_cons {e : Sym2 α} (h : (Graph.ofSimpleGraph H).IsLink e x y)
    (p : (Graph.ofSimpleGraph H).Walk y z) :
    (cons e h p).toSimpleGraph =
      .cons ((Graph.ofSimpleGraph_adj_iff x y).mp ⟨e, h⟩) p.toSimpleGraph :=
  (rfl)

@[simp]
theorem length_toSimpleGraph (p : (Graph.ofSimpleGraph H).Walk x y) :
    p.toSimpleGraph.length = p.length := by
  induction p <;> simp_all

@[simp]
theorem support_toSimpleGraph (p : (Graph.ofSimpleGraph H).Walk x y) :
    p.toSimpleGraph.support = p.support := by
  induction p <;> simp_all

@[simp]
theorem edges_toSimpleGraph (p : (Graph.ofSimpleGraph H).Walk x y) :
    p.toSimpleGraph.edges = p.edges := by
  induction p with
  | nil => simp
  | cons e h p ih =>
      rw [Graph.ofSimpleGraph_isLink] at h
      simp only [toSimpleGraph_cons, SimpleGraph.Walk.edges_cons, Graph.Walk.edges_cons, ih]
      exact congrArg (· :: p.edges) h.1.symm

@[simp]
theorem toSimpleGraph_append (p : (Graph.ofSimpleGraph H).Walk x y)
    (q : (Graph.ofSimpleGraph H).Walk y z) :
    (p.append q).toSimpleGraph = p.toSimpleGraph.append q.toSimpleGraph := by
  induction p <;> simp_all

end Graph.Walk

namespace SimpleGraph.Walk

variable {α : Type u} {H : SimpleGraph α} {x y : α}

@[simp]
theorem toSimpleGraph_toGraph (p : H.Walk x y) : p.toGraph.toSimpleGraph = p := by
  induction p <;> simp_all

end SimpleGraph.Walk

namespace Graph.Walk

variable {α : Type u} {H : SimpleGraph α} {x y : α}

@[simp]
theorem toGraph_toSimpleGraph (p : (Graph.ofSimpleGraph H).Walk x y) :
    p.toSimpleGraph.toGraph = p := by
  induction p with
  | nil => simp
  | cons e h p ih =>
      rw [Graph.ofSimpleGraph_isLink] at h
      rcases h with ⟨rfl, _⟩
      simp [ih]

@[simp]
theorem toSimpleGraph_reverse (p : (Graph.ofSimpleGraph H).Walk x y) :
    p.reverse.toSimpleGraph = p.toSimpleGraph.reverse := by
  conv_lhs => rw [← toGraph_toSimpleGraph p, ← SimpleGraph.Walk.toGraph_reverse,
    SimpleGraph.Walk.toSimpleGraph_toGraph]

/-- The traced graph of a walk in `Graph.ofSimpleGraph H` becomes the subgraph traced by the
corresponding simple-graph walk. -/
@[simp]
theorem toSimpleGraphSubgraph_walkGraph (p : (Graph.ofSimpleGraph H).Walk x y)
    (h : (Graph.ofSimpleGraph H).walkGraph p ≤ Graph.ofSimpleGraph H) :
    ((Graph.ofSimpleGraph H).walkGraph p).toSimpleGraphSubgraph h =
      p.toSimpleGraph.toSubgraph := by
  ext a b
  · simp
  · rw [← SimpleGraph.Subgraph.mem_edgeSet, ← SimpleGraph.Subgraph.mem_edgeSet]
    simp

/-- Converting the subgraph traced by a simple-graph walk to a graph recovers the graph traced by
the corresponding edge-labelled walk. -/
@[simp]
theorem _root_.SimpleGraph.Walk.toGraph_toSubgraph (p : H.Walk x y) :
    p.toSubgraph.toGraph = (Graph.ofSimpleGraph H).walkGraph p.toGraph := by
  have h := Graph.Walk.toSimpleGraphSubgraph_walkGraph p.toGraph
    (p.toGraph.walkGraph_le (by simp))
  apply_fun SimpleGraph.Subgraph.toGraph at h
  rw [Graph.toGraph_toSimpleGraphSubgraph, SimpleGraph.Walk.toSimpleGraph_toGraph] at h
  exact h.symm

@[simp]
theorem nil_toSimpleGraph_iff (p : (Graph.ofSimpleGraph H).Walk x y) :
    p.toSimpleGraph.Nil ↔ p.Nil := by
  rw [← SimpleGraph.Walk.length_eq_zero_iff, ← Graph.Walk.length_eq_zero_iff,
    length_toSimpleGraph]

end Graph.Walk

namespace SimpleGraph

variable {α : Type u} {H : SimpleGraph α} {x y : α}

namespace Walk

@[simp]
theorem nil_toGraph_iff (p : H.Walk x y) : p.toGraph.Nil ↔ p.Nil := by
  rw [← Graph.Walk.length_eq_zero_iff, ← SimpleGraph.Walk.length_eq_zero_iff,
    length_toGraph]

end Walk

/-- Walks in a simple graph are equivalent to edge-labelled walks in its associated `Graph`. -/
def walkEquivOfSimpleGraph (H : SimpleGraph α) (x y : α) :
    H.Walk x y ≃ (Graph.ofSimpleGraph H).Walk x y where
  toFun := Walk.toGraph
  invFun := Graph.Walk.toSimpleGraph
  left_inv := Walk.toSimpleGraph_toGraph
  right_inv := Graph.Walk.toGraph_toSimpleGraph

@[simp]
theorem walkEquivOfSimpleGraph_apply (H : SimpleGraph α) (p : H.Walk x y) :
    H.walkEquivOfSimpleGraph x y p = p.toGraph := (rfl)

@[simp]
theorem walkEquivOfSimpleGraph_symm_apply (H : SimpleGraph α)
    (p : (Graph.ofSimpleGraph H).Walk x y) :
    (H.walkEquivOfSimpleGraph x y).symm p = p.toSimpleGraph := (rfl)

/-- Endpoint-indexed walks in a simple graph are equivalent to endpoint-indexed walks in its
associated `Graph`. -/
def sigmaWalkEquivOfSimpleGraph (H : SimpleGraph α) :
    (Σ u v : α, H.Walk u v) ≃ Σ u v : α, (Graph.ofSimpleGraph H).Walk u v :=
  Equiv.sigmaCongrRight fun u ↦ Equiv.sigmaCongrRight fun v ↦ H.walkEquivOfSimpleGraph u v

@[simp]
theorem sigmaWalkEquivOfSimpleGraph_apply (H : SimpleGraph α) (w : Σ u v : α, H.Walk u v) :
    H.sigmaWalkEquivOfSimpleGraph w = ⟨w.1, w.2.1, w.2.2.toGraph⟩ := (rfl)

@[simp]
theorem sigmaWalkEquivOfSimpleGraph_symm_apply (H : SimpleGraph α)
    (w : Σ u v : α, (Graph.ofSimpleGraph H).Walk u v) :
    H.sigmaWalkEquivOfSimpleGraph.symm w = ⟨w.1, w.2.1, w.2.2.toSimpleGraph⟩ := (rfl)

namespace Walk

@[simp]
theorem isTrail_toGraph_iff (p : H.Walk x y) : p.toGraph.IsTrail ↔ p.IsTrail := by
  rw [Graph.Walk.isTrail_def, SimpleGraph.Walk.isTrail_def, edges_toGraph]

@[simp]
theorem isPath_toGraph_iff (p : H.Walk x y) : p.toGraph.IsPath ↔ p.IsPath := by
  rw [Graph.Walk.isPath_def, SimpleGraph.Walk.isPath_def, support_toGraph]

/-- The walk equivalence identifies simple-graph cycles with edge-labelled multigraph cycles. -/
@[simp]
theorem isCycle_toGraph_iff (p : H.Walk x x) : p.toGraph.IsCycle ↔ p.IsCycle := by
  have hne : ¬ p.toGraph.Nil ↔ ¬ p.Nil := not_congr (nil_toGraph_iff p)
  simp only [Graph.Walk.isCycle_def, SimpleGraph.Walk.isCycle_def,
    SimpleGraph.Walk.isTrail_def, support_toGraph, edges_toGraph, ne_eq,
    Graph.Walk.eq_nil_iff_nil, SimpleGraph.Walk.eq_nil_iff_nil]
  rw [hne]
  tauto

/-- Converting simple-graph walks to edge-labelled walks preserves and reflects internal
vertex-disjointness. -/
@[simp]
theorem internallyDisjoint_toGraph_iff (p q : H.Walk x y) :
    p.toGraph.InternallyDisjoint q.toGraph ↔ p.InternallyDisjoint q := by
  simp only [Graph.Walk.internallyDisjoint_def, internallyDisjoint_def, support_toGraph]

/-- Converting simple-graph walks to edge-labelled walks preserves and reflects
edge-disjointness. -/
theorem disjoint_edges_toGraph_iff {x' y' : α} (p : H.Walk x y) (q : H.Walk x' y') :
    p.toGraph.edges.Disjoint q.toGraph.edges ↔ p.edges.Disjoint q.edges := by
  simp only [edges_toGraph]

end Walk

/-- Multigraph reachability in `Graph.ofSimpleGraph H` is simple-graph reachability in `H`. -/
@[simp]
theorem reachable_ofSimpleGraph_iff (H : SimpleGraph α) (x y : α) :
    (Graph.ofSimpleGraph H).Reachable x y ↔ H.Reachable x y := by
  rw [Graph.reachable_def, SimpleGraph.Reachable]
  constructor
  · rintro ⟨_, ⟨p⟩⟩
    exact ⟨p.toSimpleGraph⟩
  · rintro ⟨p⟩
    exact ⟨by simp, ⟨p.toGraph⟩⟩

end SimpleGraph

namespace Graph.Walk

variable {α : Type u} {H : SimpleGraph α} {x y : α}

@[simp]
theorem isTrail_toSimpleGraph_iff (p : (Graph.ofSimpleGraph H).Walk x y) :
    p.toSimpleGraph.IsTrail ↔ p.IsTrail := by
  rw [← SimpleGraph.Walk.isTrail_toGraph_iff, toGraph_toSimpleGraph]

@[simp]
theorem isPath_toSimpleGraph_iff (p : (Graph.ofSimpleGraph H).Walk x y) :
    p.toSimpleGraph.IsPath ↔ p.IsPath := by
  rw [← SimpleGraph.Walk.isPath_toGraph_iff, toGraph_toSimpleGraph]

@[simp]
theorem isCycle_toSimpleGraph_iff (p : (Graph.ofSimpleGraph H).Walk x x) :
    p.toSimpleGraph.IsCycle ↔ p.IsCycle := by
  rw [← SimpleGraph.Walk.isCycle_toGraph_iff, toGraph_toSimpleGraph]

/-- Forgetting the redundant edge labels preserves and reflects internal vertex-disjointness. -/
@[simp]
theorem internallyDisjoint_toSimpleGraph_iff
    (p q : (Graph.ofSimpleGraph H).Walk x y) :
    p.toSimpleGraph.InternallyDisjoint q.toSimpleGraph ↔ p.InternallyDisjoint q := by
  rw [← SimpleGraph.Walk.internallyDisjoint_toGraph_iff, toGraph_toSimpleGraph,
    toGraph_toSimpleGraph]

/-- Forgetting the redundant edge labels preserves and reflects edge-disjointness. -/
theorem disjoint_edges_toSimpleGraph_iff {x' y' : α}
    (p : (Graph.ofSimpleGraph H).Walk x y) (q : (Graph.ofSimpleGraph H).Walk x' y') :
    p.toSimpleGraph.edges.Disjoint q.toSimpleGraph.edges ↔ p.edges.Disjoint q.edges := by
  simp only [edges_toSimpleGraph]

end Graph.Walk

namespace SimpleGraph.Walk

variable {α : Type u} {β : Type*} {G : Graph α β} {x y z : G.vertexSet}

/-- Lift a walk in the underlying simple graph of a multigraph by choosing one actual edge for
each adjacency. The lift preserves the visited vertices but makes no canonical choice among
parallel edges. -/
noncomputable def liftToGraph {G : Graph α β} :
    {x y : G.vertexSet} → G.toSimpleGraph.Walk x y → G.Walk x y
  | _, _, .nil => .nil
  | _, _, .cons h p =>
      .cons (Classical.choose h.2) (Classical.choose_spec h.2) (liftToGraph p)

@[simp]
theorem liftToGraph_nil {G : Graph α β} (x : G.vertexSet) :
    (SimpleGraph.Walk.nil : G.toSimpleGraph.Walk x x).liftToGraph = .nil :=
  (rfl)

@[simp]
theorem liftToGraph_cons (h : G.toSimpleGraph.Adj x y) (p : G.toSimpleGraph.Walk y z) :
    (SimpleGraph.Walk.cons h p).liftToGraph =
      .cons (Classical.choose h.2) (Classical.choose_spec h.2) p.liftToGraph :=
  (rfl)

@[simp]
theorem liftToGraph_append (p : G.toSimpleGraph.Walk x y) (q : G.toSimpleGraph.Walk y z) :
    (p.append q).liftToGraph = p.liftToGraph.append q.liftToGraph := by
  induction p with
  | nil => rw [nil_append, liftToGraph_nil, Graph.Walk.nil_append]
  | cons h p ih =>
      rw [cons_append, liftToGraph_cons, liftToGraph_cons, ih, Graph.Walk.cons_append]

/-- Lifting a simplified walk preserves its vertex sequence, after forgetting the actual-vertex
membership proofs. -/
@[simp]
theorem support_liftToGraph (p : G.toSimpleGraph.Walk x y) :
    p.liftToGraph.support = p.support.map Subtype.val := by
  induction p with
  | nil => simp only [liftToGraph_nil, Graph.Walk.support_nil, support_nil, List.map_cons,
      List.map_nil]
  | cons h p ih =>
      rw [liftToGraph_cons, Graph.Walk.support_cons, ih, support_cons, List.map_cons]

/-- Lifting walks of the underlying simple graph preserves and reflects internal disjointness,
since the lift keeps every vertex sequence. -/
@[simp]
theorem internallyDisjoint_liftToGraph_iff {p q : G.toSimpleGraph.Walk x y} :
    p.liftToGraph.InternallyDisjoint q.liftToGraph ↔ p.InternallyDisjoint q := by
  simp only [Graph.Walk.internallyDisjoint_def, internallyDisjoint_def, support_liftToGraph,
    List.forall_mem_map, List.mem_map_of_injective Subtype.val_injective, Subtype.val_inj]

/-- Lifting preserves and reflects disjointness of whole supports, including for walks with
different endpoints. -/
theorem disjoint_support_liftToGraph_iff {s t s' t' : G.vertexSet}
    (p : G.toSimpleGraph.Walk s t) (q : G.toSimpleGraph.Walk s' t') :
    p.liftToGraph.support.Disjoint q.liftToGraph.support ↔ p.support.Disjoint q.support := by
  simp only [support_liftToGraph]
  exact ⟨List.Disjoint.of_map, List.disjoint_map Subtype.val_injective⟩

/-- Lifting a simplified walk preserves its length. -/
@[simp]
theorem length_liftToGraph (p : G.toSimpleGraph.Walk x y) :
    p.liftToGraph.length = p.length := by
  induction p <;> simp_all

/-- Walks with the same vertex sequence have the same length, even when one records edge labels
and the other lies in the underlying simple graph. -/
theorem length_eq_of_support_unattach_eq (q : G.toSimpleGraph.Walk x y) (p : G.Walk x y)
    (hsupport : q.support.unattach = p.support) : q.length = p.length := by
  have := congrArg List.length hsupport
  simpa only [List.length_unattach, SimpleGraph.Walk.length_support,
    Graph.Walk.length_support, Nat.add_right_cancel_iff] using this

/-- A lifted walk is a path exactly when the simplified walk is a path. -/
@[simp]
theorem isPath_liftToGraph_iff (p : G.toSimpleGraph.Walk x y) :
    p.liftToGraph.IsPath ↔ p.IsPath := by
  rw [Graph.Walk.isPath_def, SimpleGraph.Walk.isPath_def, support_liftToGraph,
    List.nodup_map_iff Subtype.val_injective]

/-- Lifting is injective: a walk in a simple graph is determined by its vertex sequence, which
the lift preserves. Distinct simplified walks therefore lift to distinct multigraph walks, even
though the lift chooses arbitrarily among parallel edges. -/
theorem liftToGraph_injective :
    Function.Injective (liftToGraph : G.toSimpleGraph.Walk x y → G.Walk x y) := fun p q h ↦
  ext_support <| List.map_injective_iff.2 Subtype.val_injective <| by
    simpa only [support_liftToGraph] using congrArg Graph.Walk.support h

/-- Two simplified walks have the same lift exactly when they are equal. -/
@[simp]
theorem liftToGraph_inj {p q : G.toSimpleGraph.Walk x y} :
    p.liftToGraph = q.liftToGraph ↔ p = q :=
  liftToGraph_injective.eq_iff

end SimpleGraph.Walk

namespace Graph

variable {α β : Type*} {G H : Graph α β}

/-- A subgraph inclusion `H ≤ G` induces a homomorphism of underlying simple graphs, sending each
actual vertex of `H` to itself. -/
def toSimpleGraphHomOfLE (hHG : H ≤ G) : H.toSimpleGraph →g G.toSimpleGraph where
  toFun z := ⟨z, hHG.vertexSet_mono z.property⟩
  map_rel' hzw :=
    ⟨fun h ↦ hzw.1 (Subtype.ext (Subtype.mk.inj h)), hzw.2.mono hHG⟩

@[simp]
theorem coe_toSimpleGraphHomOfLE_apply (hHG : H ≤ G) (z : V(H)) :
    (toSimpleGraphHomOfLE hHG z : α) = z := (rfl)

/-- Reachability by an edge-labelled walk gives reachability in the underlying simple graph. -/
theorem Reachable.toSimpleGraph_reachable {x y : α} (h : G.Reachable x y) :
    G.toSimpleGraph.Reachable ⟨x, h.left_mem⟩ ⟨y, h.right_mem⟩ := by
  obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp h
  suffices ∀ hx hy, G.toSimpleGraph.Reachable ⟨x, hx⟩ ⟨y, hy⟩ from this _ _
  clear h
  induction p with
  | nil => exact fun _ _ ↦ .rfl
  | @cons x y z e hxy p ih =>
      intro _ hz
      refine SimpleGraph.Reachable.trans ?_ (ih hxy.right_mem hz)
      by_cases hne : x = y
      · subst hne
        exact SimpleGraph.Reachable.rfl
      · exact SimpleGraph.Adj.reachable ⟨fun h ↦ hne (congrArg Subtype.val h), e, hxy⟩

/-- Reachability in the underlying simple graph is reachability by an edge-labelled walk. -/
@[simp]
theorem toSimpleGraph_reachable_iff {u v : V(G)} :
    G.toSimpleGraph.Reachable u v ↔ G.Reachable u v := by
  refine ⟨?_, fun h ↦ h.toSimpleGraph_reachable⟩
  rintro ⟨p⟩
  exact p.liftToGraph.reachable u.property

/-- An actual vertex isolated in the underlying simple graph reaches exactly itself, even if it
has loops. -/
-- The forward implication reuses Mathlib's
-- `SimpleGraph.not_reachable_of_neighborSet_left_eq_empty`.
@[simp]
theorem reachable_iff_eq_of_isIsolated {x y : α} (hx : x ∈ V(G))
    (hxi : G.toSimpleGraph.IsIsolated ⟨x, hx⟩) : G.Reachable x y ↔ x = y := by
  constructor
  · intro hxy
    by_contra hne
    exact SimpleGraph.not_reachable_of_neighborSet_left_eq_empty
      (fun h ↦ hne (congrArg Subtype.val h)) hxi.neighborSet_eq_empty
      ((toSimpleGraph_reachable_iff (G := G) (u := ⟨x, hx⟩)
        (v := ⟨y, hxy.right_mem⟩)).mpr hxy)
  · rintro rfl
    exact Reachable.refl hx

/-- Two actual vertices are reachable after deleting `S` exactly when some walk between them in
the underlying simple graph avoids `S`. -/
theorem toSimpleGraph_reachable_deleteVerts_iff_exists_walk {S : Set α} {x y : V(G)} :
    (G.deleteVerts S).Reachable x y ↔ ∃ p : G.toSimpleGraph.Walk x y, ∀ z ∈ p.support, ↑z ∉ S := by
  constructor
  · intro h
    obtain ⟨p⟩ := (toSimpleGraph_reachable_iff (G := G.deleteVerts S) (u := ⟨x, h.left_mem⟩)
      (v := ⟨y, h.right_mem⟩)).mpr h
    refine ⟨(p.map (toSimpleGraphHomOfLE deleteVerts_le)).copy
      (Subtype.ext (coe_toSimpleGraphHomOfLE_apply _ _))
      (Subtype.ext (coe_toSimpleGraphHomOfLE_apply _ _)), fun z hz ↦ ?_⟩
    rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map] at hz
    obtain ⟨z, -, rfl⟩ := List.mem_map.mp hz
    have hz : (z : α) ∈ V(G) ∧ (z : α) ∉ S := by
      simpa only [vertexSet_deleteVerts, Set.mem_sdiff] using z.property
    rw [coe_toSimpleGraphHomOfLE_apply]
    exact hz.2
  · rintro ⟨p, hp⟩
    refine reachable_deleteVerts_iff_exists_walk.mpr ⟨p.liftToGraph, x.property, fun z hz ↦ ?_⟩
    rw [SimpleGraph.Walk.support_liftToGraph] at hz
    obtain ⟨z, hz', rfl⟩ := List.mem_map.mp hz
    exact hp z hz'

/-- Deletion in a multigraph agrees with deletion in its simplification, retaining the original
endpoints. -/
theorem toSimpleGraph_reachable_induce_compl_iff {X : Set α} {s t : V(G)}
    (hs : (s : α) ∉ X) (ht : (t : α) ∉ X) :
    (G.toSimpleGraph.induce {v : V(G) | (v : α) ∉ X}).Reachable ⟨s, hs⟩ ⟨t, ht⟩ ↔
      (G.deleteVerts X).Reachable s t := by
  rw [← SimpleGraph.Iso.reachable_iff (φ := (G.toSimpleGraphDeleteVertsIso X).symm),
    toSimpleGraph_reachable_iff]
  simp

end Graph

namespace SimpleGraph.Subgraph

variable {α : Type u} {H : SimpleGraph α} {S : H.Subgraph}

/-- Transfer an ambient simple-graph walk contained in `S` to an edge-labelled walk in
`S.toGraph`. -/
def walkToGraph {x y : α} (p : H.Walk x y) (hp : p.toSubgraph ≤ S) : S.toGraph.Walk x y :=
  p.toGraph.transfer S.toGraph_le_ofSimpleGraph fun e he ↦ by
    rw [S.edgeSet_toGraph]; rw [SimpleGraph.Walk.edges_toGraph] at he
    exact Subgraph.edgeSet_mono hp (p.mem_edges_toSubgraph.mpr he)

@[simp]
theorem mapLe_walkToGraph {x y : α} (p : H.Walk x y) (hp : p.toSubgraph ≤ S) :
    (S.walkToGraph p hp).mapLe S.toGraph_le_ofSimpleGraph = p.toGraph :=
  Graph.Walk.mapLe_transfer S.toGraph_le_ofSimpleGraph p.toGraph _

@[simp]
theorem walkToGraph_nil {x : α} (hx : (SimpleGraph.Walk.nil : H.Walk x x).toSubgraph ≤ S) :
    S.walkToGraph .nil hx = .nil :=
  Graph.Walk.mapLe_injective S.toGraph_le_ofSimpleGraph x x (by simp)

@[simp]
theorem walkToGraph_cons {x y z : α} (h : H.Adj x y) (p : H.Walk y z)
    (hp : (SimpleGraph.Walk.cons h p).toSubgraph ≤ S) :
    S.walkToGraph (.cons h p) hp =
      .cons s(x, y) ((S.toGraph_isLink _ _ _).mpr ⟨rfl, hp.2 (by simp)⟩)
        (S.walkToGraph p (le_trans le_sup_right hp)) :=
  Graph.Walk.mapLe_injective S.toGraph_le_ofSimpleGraph x z (by simp)

/-- `walkToGraph` is independent of the proof that `p.toSubgraph ≤ S`. -/
theorem walkToGraph_congr {x y : α} {p q : H.Walk x y}
    (hp : p.toSubgraph ≤ S) (hq : q.toSubgraph ≤ S) (hpq : p = q) :
    S.walkToGraph p hp = S.walkToGraph q hq := by
  subst hpq
  rfl

@[simp]
theorem support_walkToGraph {x y : α} (p : H.Walk x y) (hp : p.toSubgraph ≤ S) :
    (S.walkToGraph p hp).support = p.support := by
  rw [← Graph.Walk.support_mapLe_eq_support S.toGraph_le_ofSimpleGraph, mapLe_walkToGraph,
    SimpleGraph.Walk.support_toGraph]

@[simp]
theorem edges_walkToGraph {x y : α} (p : H.Walk x y) (hp : p.toSubgraph ≤ S) :
    (S.walkToGraph p hp).edges = p.edges := by
  rw [← Graph.Walk.edges_mapLe_eq_edges S.toGraph_le_ofSimpleGraph, mapLe_walkToGraph,
    SimpleGraph.Walk.edges_toGraph]

@[simp]
theorem length_walkToGraph {x y : α} (p : H.Walk x y) (hp : p.toSubgraph ≤ S) :
    (S.walkToGraph p hp).length = p.length := by
  rw [← Graph.Walk.length_mapLe S.toGraph_le_ofSimpleGraph, mapLe_walkToGraph,
    SimpleGraph.Walk.length_toGraph]

@[simp]
theorem walkToGraph_append {x y z : α} (p : H.Walk x y) (q : H.Walk y z)
    (hpq : (p.append q).toSubgraph ≤ S) :
    S.walkToGraph (p.append q) hpq =
      (S.walkToGraph p (le_trans (by rw [SimpleGraph.Walk.toSubgraph_append]; exact le_sup_left)
        hpq)).append
      (S.walkToGraph q (le_trans (by rw [SimpleGraph.Walk.toSubgraph_append]; exact le_sup_right)
        hpq)) :=
  Graph.Walk.mapLe_injective S.toGraph_le_ofSimpleGraph x z (by simp)

@[simp]
theorem reverse_walkToGraph {x y : α} (p : H.Walk x y) (hp : p.toSubgraph ≤ S) :
    (S.walkToGraph p hp).reverse =
      S.walkToGraph p.reverse (by simpa [SimpleGraph.Walk.toSubgraph_reverse] using hp) :=
  Graph.Walk.mapLe_injective S.toGraph_le_ofSimpleGraph y x (by
    rw [← Graph.Walk.reverse_mapLe, mapLe_walkToGraph, mapLe_walkToGraph,
      SimpleGraph.Walk.toGraph_reverse])

@[simp]
theorem nil_walkToGraph_iff {x y : α} (p : H.Walk x y) (hp : p.toSubgraph ≤ S) :
    (S.walkToGraph p hp).Nil ↔ p.Nil := by
  cases p <;> simp

@[simp]
theorem isTrail_walkToGraph_iff {x y : α} (p : H.Walk x y) (hp : p.toSubgraph ≤ S) :
    (S.walkToGraph p hp).IsTrail ↔ p.IsTrail := by
  rw [← Graph.Walk.isTrail_mapLe S.toGraph_le_ofSimpleGraph, mapLe_walkToGraph,
    SimpleGraph.Walk.isTrail_toGraph_iff]

@[simp]
theorem isPath_walkToGraph_iff {x y : α} (p : H.Walk x y) (hp : p.toSubgraph ≤ S) :
    (S.walkToGraph p hp).IsPath ↔ p.IsPath := by
  rw [← Graph.Walk.isPath_mapLe S.toGraph_le_ofSimpleGraph, mapLe_walkToGraph,
    SimpleGraph.Walk.isPath_toGraph_iff]

@[simp]
theorem isCycle_walkToGraph_iff {x : α} (p : H.Walk x x) (hp : p.toSubgraph ≤ S) :
    (S.walkToGraph p hp).IsCycle ↔ p.IsCycle := by
  rw [← Graph.Walk.isCycle_mapLe S.toGraph_le_ofSimpleGraph, mapLe_walkToGraph,
    SimpleGraph.Walk.isCycle_toGraph_iff]

@[simp]
theorem walkGraph_walkToGraph {x y : α} (p : H.Walk x y) (hp : p.toSubgraph ≤ S) :
    S.toGraph.walkGraph (S.walkToGraph p hp) = p.toSubgraph.toGraph := by
  rw [← Graph.Walk.walkGraph_mapLe S.toGraph_le_ofSimpleGraph, mapLe_walkToGraph,
    SimpleGraph.Walk.toGraph_toSubgraph]

@[simp]
theorem walkToGraph_inj {x y : α} {p q : H.Walk x y}
    (hp : p.toSubgraph ≤ S) (hq : q.toSubgraph ≤ S) :
    S.walkToGraph p hp = S.walkToGraph q hq ↔ p = q :=
  ⟨fun h ↦ by
    have hmap := congrArg (fun w ↦ (w.mapLe S.toGraph_le_ofSimpleGraph).toSimpleGraph) h
    simpa only [mapLe_walkToGraph, SimpleGraph.Walk.toSimpleGraph_toGraph] using hmap,
    walkToGraph_congr hp hq⟩

@[simp]
theorem walkToGraph_toSimpleGraph_mapLe {x y : α} (q : S.toGraph.Walk x y)
    (hq : (q.mapLe S.toGraph_le_ofSimpleGraph).toSimpleGraph.toSubgraph ≤ S) :
    S.walkToGraph (q.mapLe S.toGraph_le_ofSimpleGraph).toSimpleGraph hq = q :=
  Graph.Walk.mapLe_injective S.toGraph_le_ofSimpleGraph x y (by simp)

/-- When `x ∈ S.verts`, an edge-labelled walk from `x` to `y` in `S.toGraph` traces a simple-graph
walk in `H` whose `toSubgraph` is contained in `S`. -/
theorem toSubgraph_toSimpleGraph_mapLe_le {x y : α} (hx : x ∈ S.verts)
    (p : S.toGraph.Walk x y) :
    (p.mapLe S.toGraph_le_ofSimpleGraph).toSimpleGraph.toSubgraph ≤ S := by
  rw [← toGraph_le_toGraph, SimpleGraph.Walk.toGraph_toSubgraph, Graph.Walk.toGraph_toSimpleGraph,
    Graph.Walk.walkGraph_mapLe]
  exact p.walkGraph_le (S.vertexSet_toGraph.symm ▸ hx)

/-- For `x ∈ S.verts`, ambient walks `p : H.Walk x y` with `p.toSubgraph ≤ S` correspond
bijectively to edge-labelled walks in `S.toGraph`. -/
def walkToGraphEquiv (S : H.Subgraph) {x : α} (hx : x ∈ S.verts) (y : α) :
    {p : H.Walk x y // p.toSubgraph ≤ S} ≃ S.toGraph.Walk x y where
  toFun p := S.walkToGraph p.val p.property
  invFun q := ⟨(q.mapLe S.toGraph_le_ofSimpleGraph).toSimpleGraph,
    S.toSubgraph_toSimpleGraph_mapLe_le hx q⟩
  left_inv _ := Subtype.ext (by simp)
  right_inv _ := by simp

@[simp] theorem walkToGraphEquiv_apply (S : H.Subgraph) {x : α} (hx : x ∈ S.verts) (y : α)
    (p : {p : H.Walk x y // p.toSubgraph ≤ S}) :
    S.walkToGraphEquiv hx y p = S.walkToGraph p.val p.property := (rfl)

@[simp] theorem coe_walkToGraphEquiv_symm_apply (S : H.Subgraph) {x : α} (hx : x ∈ S.verts) (y : α)
    (q : S.toGraph.Walk x y) :
    ((S.walkToGraphEquiv hx y).symm q : H.Walk x y) =
      (q.mapLe S.toGraph_le_ofSimpleGraph).toSimpleGraph := (rfl)

/-- Reachability in `S.toGraph` agrees with reachability in `S.coe` on `S.verts`. -/
@[simp]
theorem reachable_toGraph_iff {x y : α} :
    S.toGraph.Reachable x y ↔
      ∃ (hx : x ∈ S.verts) (hy : y ∈ S.verts), S.coe.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  have key (hx : x ∈ S.verts) (hy : y ∈ S.verts) :
      S.toGraph.Reachable x y ↔ S.coe.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
    simpa only [coe_toSimpleGraphToGraphIso_symm_apply] using
      (Graph.toSimpleGraph_reachable_iff (G := S.toGraph)
        (u := S.toSimpleGraphToGraphIso.symm ⟨x, hx⟩)
        (v := S.toSimpleGraphToGraphIso.symm ⟨y, hy⟩)).symm.trans
        S.toSimpleGraphToGraphIso.symm.reachable_iff
  exact ⟨fun h ↦ ⟨S.vertexSet_toGraph ▸ h.left_mem, S.vertexSet_toGraph ▸ h.right_mem,
    (key _ _).mp h⟩, fun ⟨hx, hy, hr⟩ ↦ (key hx hy).mpr hr⟩

end SimpleGraph.Subgraph
