/-
Copyright (c) 2026 Tau Ceti Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Incidence counts for multigraphs

This file counts actual multigraph edge identities incident to vertices and vertex sets.  The two
vertex counts differ only in their treatment of loops: `Graph.incidenceCount` counts a loop once,
while `Graph.nonloopIncidenceCount` discards it.  Parallel edges are always counted separately.
Both definitions use `Set.ncard`, so they return zero when the set being counted is infinite.

For finite sets of actual vertices, `Graph.neighborsIn G S T` is the set of vertices in `T`
joined by an edge to a vertex in `S`, ignoring edge multiplicity.  For arbitrary vertex sets,
`Graph.edgesBetween G A B` is the set of edges with one end in `A` and the other in `B`.

For finite actual edge sets, `Graph.internalEdges` and `Graph.incidentEdges` provide the finite
sets of edges internal to, or incident with, a finite set of actual vertices.  These are the
counting objects used by degree arguments and by orientation constraints.  The comparison with
`SimpleGraph.degree` shows that the multigraph count specializes to the usual simple-graph degree;
likewise, on `Graph.ofSimpleGraph H` the internal and incident edges of a vertex set `S` are the
edges of `H` in `H.edgeFinset ∩ S.sym2` and those with an end in `S`.
The edge-deletion results record that surviving incident edges together with deleted incident
edges account for the original incidence count.
-/

public section

open Set

universe u v

namespace Graph

/-! ## Neighbours within a set of vertices -/

section neighborsIn

variable {α : Type u} {β : Type v} {G : Graph α β}
variable {S S' T : Finset V(G)} {y : V(G)}

variable (G) in
/-- The actual vertices of `T` joined by an edge to some vertex of `S`. A vertex joined to `S` by
several parallel edges occurs once. -/
noncomputable def neighborsIn (S T : Finset V(G)) : Finset V(G) := by
  classical
  exact T.filter fun y ↦ ∃ x ∈ S, G.Adj x y

@[simp]
theorem mem_neighborsIn : y ∈ G.neighborsIn S T ↔ y ∈ T ∧ ∃ x ∈ S, G.Adj x y := by
  classical
  simp [neighborsIn]

theorem neighborsIn_subset : G.neighborsIn S T ⊆ T :=
  fun _ hy ↦ (mem_neighborsIn.1 hy).1

@[gcongr]
theorem neighborsIn_mono (hS : S ⊆ S') : G.neighborsIn S T ⊆ G.neighborsIn S' T := by
  intro y hy
  obtain ⟨hyT, x, hx, hxy⟩ := mem_neighborsIn.1 hy
  exact mem_neighborsIn.2 ⟨hyT, x, hS hx, hxy⟩

@[simp]
theorem neighborsIn_empty_left : G.neighborsIn ∅ T = ∅ := by
  ext; simp

@[simp]
theorem neighborsIn_empty_right : G.neighborsIn S ∅ = ∅ := by
  ext; simp

end neighborsIn

/-! ## Edges between two sets of vertices -/

section edgesBetween

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- The edges of a multigraph with one end in `A` and the other in `B`. -/
def edgesBetween (G : Graph α β) (A B : Set α) : Set β := {e | ∃ x ∈ A, ∃ y ∈ B, G.IsLink e x y}

@[simp]
theorem mem_edgesBetween {A B : Set α} {e : β} :
    e ∈ G.edgesBetween A B ↔ ∃ x ∈ A, ∃ y ∈ B, G.IsLink e x y := Iff.rfl

theorem edgesBetween_comm (G : Graph α β) (A B : Set α) :
    G.edgesBetween A B = G.edgesBetween B A := by
  ext e
  constructor <;> exact fun ⟨x, hx, y, hy, hxy⟩ ↦ ⟨y, hy, x, hx, hxy.symm⟩

/-- An edge with ends `x` and `y` joins `A` and `B` when one of its ends lies in `A` and the other
in `B`. -/
theorem IsLink.mem_edgesBetween_iff {A B : Set α} {e : β} {x y : α} (h : G.IsLink e x y) :
    e ∈ G.edgesBetween A B ↔ (x ∈ A ∧ y ∈ B) ∨ (y ∈ A ∧ x ∈ B) := by
  grind [mem_edgesBetween, isLink_comm, h.eq_and_eq_or_eq_and_eq]

theorem edgesBetween_subset_edgeSet (G : Graph α β) (A B : Set α) :
    G.edgesBetween A B ⊆ E(G) :=
  fun _ ⟨_, _, _, _, h⟩ ↦ h.edge_mem

end edgesBetween

variable {α : Type u} {β : Type v} (G : Graph α β)

/-- The `Set.ncard` of the nonloop edge identities incident to a vertex of a multigraph.
Parallel edges are counted separately; the result is zero when this set is infinite. -/
noncomputable def nonloopIncidenceCount (x : α) : ℕ :=
  (G.incidenceSet x \ G.loopSet x).ncard

/-- The `Set.ncard` of the edge identities incident to a vertex of a multigraph, counting each
loop once and counting parallel edges separately. The result is zero when this set is infinite. -/
noncomputable def incidenceCount (x : α) : ℕ :=
  (G.incidenceSet x).ncard

theorem nonloopIncidenceCount_def (x : α) :
    G.nonloopIncidenceCount x = (G.incidenceSet x \ G.loopSet x).ncard := (rfl)

theorem incidenceCount_def (x : α) : G.incidenceCount x = (G.incidenceSet x).ncard := (rfl)

/-- The incidence set of a vertex is finite when the graph has finitely many actual edges. -/
theorem finite_incidenceSet [Finite G.edgeSet] (x : α) : (G.incidenceSet x).Finite :=
  (Set.finite_coe_iff.mp inferInstance).subset (G.incidenceSet_subset_edgeSet x)

/-- The loop set of a vertex is finite when the graph has finitely many actual edges. -/
theorem finite_loopSet [Finite G.edgeSet] (x : α) : (G.loopSet x).Finite :=
  (G.finite_incidenceSet x).subset (G.loopSet_subset_incidenceSet x)

/-- The `Set.ncard` of the set of edges that are not loops and have an end in `X` is at most the sum
over `X` of the numbers `G.nonloopIncidenceCount x`. Parallel edges are counted separately. If this
set of edges is finite, for instance if `G` has finitely many edges, then this is a bound on their
number; if it is infinite, then its `Set.ncard` is `0`. -/
theorem ncard_biUnion_incidenceSet_sdiff_loopSet_le (X : Set α) :
    (⋃ x ∈ X, G.incidenceSet x \ G.loopSet x).ncard ≤ ∑ᶠ x ∈ X, G.nonloopIncidenceCount x := by
  set F := ⋃ x ∈ X, G.incidenceSet x \ G.loopSet x with hF
  obtain hinf | hfin := F.finite_or_infinite.symm
  · simp [hinf.ncard]
  -- Only the finitely many vertices of `X` with a nonloop edge contribute.
  let Y := {x ∈ X | (G.incidenceSet x \ G.loopSet x).Nonempty}
  have hY : Y.Finite := by
    have hends (e : β) : {x | G.Inc e x}.Finite := by
      by_cases he : e ∈ E(G)
      · obtain ⟨y, z, hyz⟩ := G.exists_isLink_of_mem_edgeSet he
        exact (toFinite {y, z}).subset fun x hx ↦ hx.eq_or_eq_of_isLink hyz
      · exact finite_empty.subset fun x hx ↦ he hx.edge_mem
    refine (hfin.biUnion fun e _ ↦ hends e).subset fun x ⟨hxX, e, he⟩ ↦ ?_
    exact mem_biUnion (mem_biUnion hxX he) he.1
  have hFY : F = ⋃ x ∈ Y, G.incidenceSet x \ G.loopSet x := by
    ext e
    simp only [hF, mem_iUnion, exists_prop]
    exact exists_congr fun x ↦ ⟨fun h ↦ ⟨⟨h.1, e, h.2⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
  calc F.ncard ≤ ∑ᶠ x ∈ Y, G.nonloopIncidenceCount x := hFY ▸ hY.ncard_biUnion_le _
    _ = ∑ᶠ x ∈ X, G.nonloopIncidenceCount x :=
      finsum_mem_inter_support_eq' _ _ _ fun x hx ↦
        ⟨fun h ↦ h.1, fun h ↦ ⟨h, nonempty_of_ncard_ne_zero hx⟩⟩

/-- When the incidence set is finite, the incident edges split into the nonloop incident edges and
the loops at the vertex. -/
theorem nonloopIncidenceCount_add_ncard_loopSet (x : α) (hfin : (G.incidenceSet x).Finite) :
    G.nonloopIncidenceCount x + (G.loopSet x).ncard = G.incidenceCount x := by
  exact Set.ncard_sdiff_add_ncard_of_subset (G.loopSet_subset_incidenceSet x) hfin

/-- A loopless multigraph has no loops at any vertex. -/
@[simp]
theorem loopSet_eq_empty [G.Loopless] (x : α) : G.loopSet x = ∅ := by
  ext e
  simp

/-- On a loopless multigraph, counting all incident edges is the same as counting nonloop
incident edges. -/
@[simp]
theorem nonloopIncidenceCount_eq_incidenceCount [G.Loopless] (x : α) :
    G.nonloopIncidenceCount x = G.incidenceCount x := by
  simp [nonloopIncidenceCount, incidenceCount]

/-- Deleting edges removes precisely the deleted members of a vertex's incidence set. -/
@[simp]
theorem incidenceSet_deleteEdges (F : Set β) (x : α) :
    (G.deleteEdges F).incidenceSet x = G.incidenceSet x \ F := by
  ext e
  simp [incidenceSet]

/-- Deleting edges removes precisely the deleted members of a vertex's loop set. -/
@[simp]
theorem loopSet_deleteEdges (F : Set β) (x : α) :
    (G.deleteEdges F).loopSet x = G.loopSet x \ F := by
  ext e
  simp

/-- The incidence count after edge deletion counts exactly the surviving incident edges. -/
theorem incidenceCount_deleteEdges (F : Set β) (x : α) :
    (G.deleteEdges F).incidenceCount x = (G.incidenceSet x \ F).ncard := by
  unfold incidenceCount
  rw [incidenceSet_deleteEdges]

/-- When the incidence set is finite, the surviving and deleted incident-edge counts add to the
original incidence count. -/
theorem incidenceCount_deleteEdges_add_ncard_inter (F : Set β) (x : α)
    (hfin : (G.incidenceSet x).Finite) :
    (G.deleteEdges F).incidenceCount x + (G.incidenceSet x ∩ F).ncard =
      G.incidenceCount x := by
  rw [incidenceCount_deleteEdges, incidenceCount]
  rw [add_comm]
  exact Set.ncard_inter_add_ncard_sdiff_eq_ncard (G.incidenceSet x) F hfin

/-- Deleting edges removes precisely the deleted members of a vertex's nonloop incidence set. -/
theorem nonloopIncidenceCount_deleteEdges (F : Set β) (x : α) :
    (G.deleteEdges F).nonloopIncidenceCount x =
      ((G.incidenceSet x \ G.loopSet x) \ F).ncard := by
  unfold nonloopIncidenceCount
  rw [incidenceSet_deleteEdges, loopSet_deleteEdges]
  congr 1
  ext e
  simp only [mem_sdiff]
  tauto

/-! ## Basic examples -/

/-- A graph with no edges has an empty incidence set at every vertex. -/
@[simp]
theorem incidenceSet_noEdge (X : Set α) (x : α) :
    (Graph.noEdge X β).incidenceSet x = ∅ := by
  ext e
  simp

/-- A graph with no edges has incidence count zero at every vertex. -/
@[simp]
theorem incidenceCount_noEdge (X : Set α) (x : α) :
    (Graph.noEdge X β).incidenceCount x = 0 := by
  simp [incidenceCount]

/-- Every edge identity of a banana graph is incident to its left endpoint. -/
@[simp]
theorem incidenceSet_banana_left (x y : α) (E : Set β) :
    (Graph.banana x y E).incidenceSet x = E := by
  ext e
  simp

/-- Every edge identity of a bouquet is incident to its unique vertex. -/
theorem incidenceSet_bouquet (x : α) (E : Set β) :
    (Graph.bouquet x E).incidenceSet x = E := by
  ext e
  simp

/-- Every edge identity of a bouquet is a loop at its unique vertex. -/
@[simp]
theorem loopSet_bouquet (x : α) (E : Set β) :
    (Graph.bouquet x E).loopSet x = E := by
  ext e
  simp

/-- A banana graph with distinct endpoints has no loops at its left endpoint. -/
@[simp]
theorem loopSet_banana_left (x y : α) (E : Set β) (hxy : x ≠ y) :
    (Graph.banana x y E).loopSet x = ∅ := by
  ext e
  simp [hxy]

/-- Every edge identity of a banana graph is incident to its left endpoint, so the incidence
count there is `E.ncard`, which is zero when `E` is infinite. -/
@[simp]
theorem incidenceCount_banana_left (x y : α) (E : Set β) :
    (Graph.banana x y E).incidenceCount x = E.ncard := by
  simp [incidenceCount]

/-- Every edge identity of a bouquet is a loop at its unique vertex, so its incidence count is
`E.ncard`, which is zero when `E` is infinite. -/
theorem incidenceCount_bouquet (x : α) (E : Set β) :
    (Graph.bouquet x E).incidenceCount x = E.ncard := by
  simp [incidenceCount]

/-- A bouquet has no nonloop incident edges, independently of how many loops it has. -/
@[simp]
theorem nonloopIncidenceCount_bouquet (x : α) (E : Set β) :
    (Graph.bouquet x E).nonloopIncidenceCount x = 0 := by
  simp [nonloopIncidenceCount]

/-- When the endpoints of a banana graph are distinct, every edge is nonloop and the count at the
left endpoint is `E.ncard`, which is zero when `E` is infinite. -/
@[simp]
theorem nonloopIncidenceCount_banana_left (x y : α) (E : Set β) (hxy : x ≠ y) :
    (Graph.banana x y E).nonloopIncidenceCount x = E.ncard := by
  simp [nonloopIncidenceCount, hxy]

section FiniteEdges

variable [Fintype G.edgeSet]

noncomputable section

/-- The actual edge identities whose two endpoints both lie in `S`. -/
def internalEdges (S : Finset G.vertexSet) : Finset G.edgeSet :=
  by
    classical
    exact Finset.univ.filter fun e ↦
      ∃ x ∈ S, ∃ y ∈ S, G.IsLink e.val x.val y.val

/-- The actual edge identities with at least one endpoint in `S`. -/
def incidentEdges (S : Finset G.vertexSet) : Finset G.edgeSet :=
  by
    classical
    exact Finset.univ.filter fun e ↦ ∃ x ∈ S, G.Inc e.val x.val

@[simp]
theorem mem_internalEdges {S : Finset G.vertexSet} {e : G.edgeSet} :
    e ∈ G.internalEdges S ↔ ∃ x ∈ S, ∃ y ∈ S, G.IsLink e.val x.val y.val := by
  classical
  simp [internalEdges]

@[simp]
theorem mem_incidentEdges {S : Finset G.vertexSet} {e : G.edgeSet} :
    e ∈ G.incidentEdges S ↔ ∃ x ∈ S, G.Inc e.val x.val := by
  classical
  simp [incidentEdges]

/-- Restricting an ambient vertex finset to actual vertices removes vertex subtypes from
internal-edge membership. Vertices outside `V(G)` do not contribute. -/
@[simp high]
theorem mem_internalEdges_subtype [DecidablePred (· ∈ V(G))]
    {S : Finset α} {e : G.edgeSet} :
    e ∈ G.internalEdges (S.subtype (· ∈ V(G))) ↔
      ∃ x ∈ S, ∃ y ∈ S, G.IsLink e.val x y := by
  simp only [mem_internalEdges, Finset.mem_subtype]
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩
    exact ⟨x, hx, y, hy, hxy⟩
  · rintro ⟨x, hx, y, hy, hxy⟩
    exact ⟨⟨x, hxy.left_mem⟩, hx, ⟨y, hxy.right_mem⟩, hy, hxy⟩

/-- Restricting an ambient vertex finset to actual vertices removes vertex subtypes from
incident-edge membership. Vertices outside `V(G)` do not contribute. -/
@[simp high]
theorem mem_incidentEdges_subtype [DecidablePred (· ∈ V(G))]
    {S : Finset α} {e : G.edgeSet} :
    e ∈ G.incidentEdges (S.subtype (· ∈ V(G))) ↔ ∃ x ∈ S, G.Inc e.val x := by
  simp only [mem_incidentEdges, Finset.mem_subtype]
  constructor
  · rintro ⟨x, hx, hex⟩
    exact ⟨x, hx, hex⟩
  · rintro ⟨x, hx, hex⟩
    exact ⟨⟨x, hex.vertex_mem⟩, hx, hex⟩

/-- Mapping internal edges into `β` and restricting `S` to actual vertices via
`S.subtype (· ∈ V(G))` give a membership criterion without edge or vertex subtypes.
Vertices of `S` outside `V(G)` do not contribute. -/
@[simp high]
theorem mem_map_internalEdges_subtype [DecidablePred (· ∈ V(G))] {S : Finset α} {e : β} :
    e ∈ (G.internalEdges (S.subtype (· ∈ V(G)))).map
      (Function.Embedding.subtype _) ↔ ∃ x ∈ S, ∃ y ∈ S, G.IsLink e x y := by
  simp only [Finset.mem_map, mem_internalEdges_subtype, Function.Embedding.subtype_apply]
  constructor
  · rintro ⟨⟨e, _⟩, ⟨x, hx, y, hy, hxy⟩, rfl⟩
    exact ⟨x, hx, y, hy, hxy⟩
  · rintro ⟨x, hx, y, hy, hxy⟩
    exact ⟨⟨e, hxy.edge_mem⟩, ⟨x, hx, y, hy, hxy⟩, rfl⟩

/-- Mapping incident edges into `β` and restricting `S` to actual vertices via
`S.subtype (· ∈ V(G))` give a membership criterion without edge or vertex subtypes.
Vertices of `S` outside `V(G)` do not contribute. -/
@[simp high]
theorem mem_map_incidentEdges_subtype [DecidablePred (· ∈ V(G))] {S : Finset α} {e : β} :
    e ∈ (G.incidentEdges (S.subtype (· ∈ V(G)))).map
      (Function.Embedding.subtype _) ↔ ∃ x ∈ S, G.Inc e x := by
  simp only [Finset.mem_map, mem_incidentEdges_subtype, Function.Embedding.subtype_apply]
  constructor
  · rintro ⟨⟨e, _⟩, ⟨x, hx, hex⟩, rfl⟩
    exact ⟨x, hx, hex⟩
  · rintro ⟨x, hx, hex⟩
    exact ⟨⟨e, hex.edge_mem⟩, ⟨x, hx, hex⟩, rfl⟩

@[simp]
theorem internalEdges_empty : G.internalEdges ∅ = ∅ := by
  ext e
  simp

@[simp]
theorem incidentEdges_empty : G.incidentEdges ∅ = ∅ := by
  ext e
  simp

@[simp]
theorem incidentEdges_univ [Fintype G.vertexSet] :
    G.incidentEdges Finset.univ = Finset.univ := by
  ext e
  simp only [mem_incidentEdges, Finset.mem_univ, iff_true]
  obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet e.property
  exact ⟨⟨x, hxy.left_mem⟩, trivial, hxy.inc_left⟩

@[simp]
theorem internalEdges_univ [Fintype G.vertexSet] :
    G.internalEdges Finset.univ = Finset.univ := by
  ext e
  simp only [mem_internalEdges, Finset.mem_univ, iff_true]
  obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet e.property
  exact ⟨⟨x, hxy.left_mem⟩, trivial, ⟨y, hxy.right_mem⟩, trivial, hxy⟩

/-- Every edge internal to `S` is incident with `S`. -/
theorem internalEdges_subset_incidentEdges (S : Finset G.vertexSet) :
    G.internalEdges S ⊆ G.incidentEdges S := by
  intro e
  simp only [mem_internalEdges, mem_incidentEdges]
  rintro ⟨x, hx, y, _, hxy⟩
  exact ⟨x, hx, hxy.inc_left⟩

/-- Enlarging a vertex set enlarges its set of internal edges. -/
theorem internalEdges_mono {S T : Finset G.vertexSet} (hST : S ⊆ T) :
    G.internalEdges S ⊆ G.internalEdges T := by
  intro e
  simp only [mem_internalEdges]
  rintro ⟨x, hx, y, hy, hxy⟩
  exact ⟨x, hST hx, y, hST hy, hxy⟩

/-- Enlarging a vertex set enlarges its set of incident edges. -/
theorem incidentEdges_mono {S T : Finset G.vertexSet} (hST : S ⊆ T) :
    G.incidentEdges S ⊆ G.incidentEdges T := by
  intro e
  simp only [mem_incidentEdges]
  rintro ⟨x, hx, hex⟩
  exact ⟨x, hST hx, hex⟩

/-- An edge has no end in `S` exactly when both of its ends lie in the complement of `S`. -/
theorem incidentEdges_compl [Fintype G.vertexSet] [DecidableEq G.vertexSet]
    [DecidableEq G.edgeSet] (S : Finset G.vertexSet) :
    (G.incidentEdges S)ᶜ = G.internalEdges Sᶜ := by
  ext e
  obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet e.property
  simp only [Finset.mem_compl, mem_incidentEdges, mem_internalEdges, not_exists, not_and]
  constructor
  · intro h
    exact ⟨⟨x, hxy.left_mem⟩, fun hx ↦ h _ hx hxy.inc_left, ⟨y, hxy.right_mem⟩,
      fun hy ↦ h _ hy hxy.inc_right, hxy⟩
  · rintro ⟨u, hu, w, hw, huw⟩ z hz hez
    obtain h | h := hez.eq_or_eq_of_isLink huw
    exacts [hu (Subtype.ext h ▸ hz), hw (Subtype.ext h ▸ hz)]

/-- Every actual edge is either incident with `S` or internal to its complement. -/
theorem card_incidentEdges_add_card_internalEdges_compl [Fintype G.vertexSet]
    [DecidableEq G.vertexSet] (S : Finset G.vertexSet) :
    (G.incidentEdges S).card + (G.internalEdges Sᶜ).card = Fintype.card G.edgeSet := by
  classical
  rw [← incidentEdges_compl, Finset.card_add_card_compl]

/-- The cardinality of the finite incident-edge set of a singleton is its incidence count. -/
theorem card_incidentEdges_singleton (x : G.vertexSet) :
    (G.incidentEdges {x}).card = G.incidenceCount x.val := by
  rw [incidenceCount]
  rw [← Set.ncard_coe_finset]
  calc
    (↑(G.incidentEdges {x}) : Set G.edgeSet).ncard =
        {e : G.edgeSet | e.val ∈ G.incidenceSet x.val}.ncard := by
      congr 1
      ext e
      simp
    _ = (G.incidenceSet x.val ∩ G.edgeSet).ncard :=
      Set.ncard_subtype (fun e ↦ e ∈ G.edgeSet) (G.incidenceSet x.val)
    _ = (G.incidenceSet x.val).ncard := by
      rw [inter_eq_left.mpr (G.incidenceSet_subset_edgeSet x.val)]

/-- The number of internal edges of a singleton is the number of loops at its vertex. -/
theorem card_internalEdges_singleton (x : G.vertexSet) :
    (G.internalEdges {x}).card = (G.loopSet x.val).ncard := by
  rw [← Set.ncard_coe_finset]
  calc
    (↑(G.internalEdges {x}) : Set G.edgeSet).ncard =
        {e : G.edgeSet | e.val ∈ G.loopSet x.val}.ncard := by
      congr 1
      ext e
      simp
    _ = (G.loopSet x.val ∩ G.edgeSet).ncard :=
      Set.ncard_subtype (fun e ↦ e ∈ G.edgeSet) (G.loopSet x.val)
    _ = (G.loopSet x.val).ncard := by
      rw [inter_eq_left.mpr <|
        (G.loopSet_subset_incidenceSet x.val).trans (G.incidenceSet_subset_edgeSet x.val)]

/-- Summing over `S` the values of the edges incident with each vertex counts every actual edge
once for each vertex of `S` incident with it. -/
theorem sum_sum_incidentEdges_eq_sum_sum_filter_inc {M : Type*} [AddCommMonoid M]
    [∀ e x, Decidable (G.Inc e x)] (S : Finset G.vertexSet) (f : G.edgeSet → M) :
    ∑ x ∈ S, ∑ e ∈ G.incidentEdges {x}, f e = ∑ e, ∑ x ∈ S with G.Inc e.val x.val, f e :=
  Finset.sum_comm' fun x e ↦ by simp [and_comm]

end

end FiniteEdges

section SimpleGraph

variable (H : SimpleGraph α)

/-- The multigraph associated to a simple graph is loopless. -/
instance : (Graph.ofSimpleGraph H).Loopless where
  not_isLoopAt e x := by
    intro he
    rw [Graph.IsLoopAt, Graph.ofSimpleGraph_isLink] at he
    rcases he with ⟨rfl, he⟩
    exact H.irrefl ((SimpleGraph.mem_edgeSet H).mp he)

/-- An edge of `Graph.ofSimpleGraph H` is incident to a vertex exactly when it is an edge of `H`
containing that vertex. -/
@[simp]
theorem inc_ofSimpleGraph {e : Sym2 α} {x : α} :
    (Graph.ofSimpleGraph H).Inc e x ↔ e ∈ H.edgeSet ∧ x ∈ e := by
  simp only [Graph.Inc, Graph.ofSimpleGraph_isLink, Sym2.mem_iff_exists]
  tauto

/-- The multigraph incidence set of `Graph.ofSimpleGraph H` is the usual simple-graph incidence
set. -/
@[simp]
theorem incidenceSet_ofSimpleGraph (x : α) :
    (Graph.ofSimpleGraph H).incidenceSet x = H.incidenceSet x := by
  ext e
  simp only [Graph.mem_incidenceSet, Graph.Inc, Graph.ofSimpleGraph_isLink,
    SimpleGraph.incidenceSet, Set.mem_sep_iff, Sym2.mem_iff_exists]
  tauto

/-- The incidence count on `Graph.ofSimpleGraph H` is the degree in `H`. -/
@[simp]
theorem incidenceCount_ofSimpleGraph (x : α) [Fintype (H.neighborSet x)] :
    (Graph.ofSimpleGraph H).incidenceCount x = H.degree x := by
  rw [incidenceCount, incidenceSet_ofSimpleGraph, SimpleGraph.ncard_incidenceSet]

open Finset in
/-- The edges of `Graph.ofSimpleGraph H` internal to a vertex set `S` are the edges of `H` with
both ends in `S`. -/
theorem map_internalEdges_ofSimpleGraph [DecidableEq α] [Fintype H.edgeSet]
    [Fintype (Graph.ofSimpleGraph H).edgeSet] (S : Finset (Graph.ofSimpleGraph H).vertexSet) :
    ((Graph.ofSimpleGraph H).internalEdges S).map (Function.Embedding.subtype _) =
      H.edgeFinset ∩ (S.map (Function.Embedding.subtype _)).sym2 := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    simp only [Finset.mem_map, mem_internalEdges, ofSimpleGraph_isLink,
      Function.Embedding.subtype_apply, Finset.mem_inter, SimpleGraph.mem_edgeFinset,
      Finset.mk_mem_sym2_iff, Subtype.exists, exists_and_right, exists_eq_right,
      edgeSet_ofSimpleGraph, exists_prop]
    constructor
    · rintro ⟨he, a, ha, b, hb, hab, -⟩
      refine ⟨he, ?_⟩
      rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨ha, hb⟩, ⟨hb, ha⟩]
    · rintro ⟨he, hx, hy⟩
      exact ⟨he, x, hx, y, hy, rfl, he⟩

open Finset in
/-- The number of edges of `Graph.ofSimpleGraph H` internal to a vertex set `S` is the number of
edges of `H` with both ends in `S`. -/
@[simp]
theorem card_internalEdges_ofSimpleGraph [DecidableEq α] [Fintype H.edgeSet]
    [Fintype (Graph.ofSimpleGraph H).edgeSet] (S : Finset (Graph.ofSimpleGraph H).vertexSet) :
    #((Graph.ofSimpleGraph H).internalEdges S) =
      #(H.edgeFinset ∩ (S.map (Function.Embedding.subtype _)).sym2) := by
  rw [← map_internalEdges_ofSimpleGraph, card_map]

open Finset in
/-- The edges of `Graph.ofSimpleGraph H` incident with a vertex set `S` are the edges of `H` with
an end in `S`. -/
theorem map_incidentEdges_ofSimpleGraph [DecidableEq α] [Fintype H.edgeSet]
    [Fintype (Graph.ofSimpleGraph H).edgeSet] (S : Finset (Graph.ofSimpleGraph H).vertexSet) :
    ((Graph.ofSimpleGraph H).incidentEdges S).map (Function.Embedding.subtype _) =
      {e ∈ H.edgeFinset | ∃ x ∈ S.map (Function.Embedding.subtype _), x ∈ e} := by
  ext e
  simp only [Finset.mem_map, mem_incidentEdges, inc_ofSimpleGraph,
    Function.Embedding.subtype_apply, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
    Subtype.exists, exists_and_right, exists_eq_right, edgeSet_ofSimpleGraph, exists_prop]
  constructor
  · rintro ⟨he, a, ha, -, hae⟩
    exact ⟨he, a, ha, hae⟩
  · rintro ⟨he, a, ha, hae⟩
    exact ⟨he, a, ha, he, hae⟩

open Finset in
/-- The number of edges of `Graph.ofSimpleGraph H` incident with a vertex set `S` is the number of
edges of `H` with an end in `S`. -/
@[simp]
theorem card_incidentEdges_ofSimpleGraph [DecidableEq α] [Fintype H.edgeSet]
    [Fintype (Graph.ofSimpleGraph H).edgeSet] (S : Finset (Graph.ofSimpleGraph H).vertexSet) :
    #((Graph.ofSimpleGraph H).incidentEdges S) =
      #{e ∈ H.edgeFinset | ∃ x ∈ S.map (Function.Embedding.subtype _), x ∈ e} := by
  rw [← map_incidentEdges_ofSimpleGraph, card_map]

end SimpleGraph

end Graph
