/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Maps
public import TauCeti.Combinatorics.Network.Walk
public import Mathlib.Data.Fintype.EquivFin

/-!
# Multigraph walks as directed walks of the bidirected arrow family

The *bidirected arrow family* `Graph.BidirectedHom G` of a multigraph `G : Graph α β` lives on its
actual vertices `V(G)`: the arrows from `x` to `y` are the edges `e` with `G.IsLink e x y`. A
nonloop edge therefore gives one arrow in each direction, a loop gives a single loop arrow, and
parallel edges give distinct parallel arrows. Directed walks along this family
(`TauCeti.ArrowWalk`) are the objects on which the network theory runs: flows, residual
reachability, and the directed forms of Menger's theorem.

This file identifies the edge-labelled walks of `G` between actual vertices with the directed
walks of its bidirected arrow family (`Graph.Walk.bidirectedEquiv`). The identification preserves
the length, the vertex sequence, and the edge sequence, hence paths. A directed cycle of the
bidirected family corresponds to an undirected cycle exactly when it traverses no edge twice: the
directed cycle `x → y → x` using the two opposite arrows of a single edge is not an undirected
cycle. In particular, reachability in `G` is reachability along the bidirected arrow family, and
reachability after deleting a set of vertices of `G` is reachability avoiding that set.

## Main definitions

* `Graph.BidirectedHom G`: the bidirected arrow family of `G`, on its actual vertices.
* `Graph.Walk.toBidirected`: a walk of `G` from an actual vertex as a directed walk.
* `TauCeti.ArrowWalk.toGraphWalk`: a directed walk of the bidirected family as a walk of `G`.
* `Graph.Walk.bidirectedEquiv`: these maps are inverse equivalences.

## Main results

* `Graph.Walk.vertices_toBidirected` and `Graph.Walk.edges_toBidirected`: the identification
  preserves vertex and edge sequences.
* `Graph.Walk.isPath_toBidirected_iff`: it preserves and reflects paths.
* `Graph.Walk.IsTrail.nodup_arrows_toBidirected` and `Graph.Walk.disjoint_arrows_toBidirected`:
  trails give directed walks with no repeated arrow, and walks with no common edge give directed
  walks with no common arrow.
* `TauCeti.ArrowWalk.mem_support_toGraphWalk_iff`: the points on the walk of a directed walk are
  the vertices it visits.
* `Graph.Walk.isCycle_iff_isCycle_toBidirected_and_isTrail`: an undirected cycle is a directed
  cycle that is a trail.
* `Graph.reachable_iff_nonempty_arrowWalk`: reachability between actual vertices is reachability
  along the bidirected arrow family.
* `Graph.reachableAvoiding_bidirectedHom_iff`: reachability after deleting a set of vertices is
  reachability along the bidirected arrow family avoiding that set.
* `Graph.reachableWithout_bidirectedHom_iff`: reachability after deleting a set of edges is
  reachability along the bidirected arrow family without the arrows those edges give.
* `TauCeti.ArrowWalk.internallyDisjoint_toGraphWalk_iff`: the identification preserves and
  reflects internal disjointness.
-/

public section

open TauCeti

universe u v

namespace Graph

variable {α : Type u} {β : Type v} (G : Graph α β)

/-- The bidirected arrow family of a multigraph on its actual vertices: the arrows from `x` to `y`
are the edges linking `x` to `y`. A nonloop edge gives one arrow in each direction and a loop gives
a single loop arrow. -/
abbrev BidirectedHom (x y : V(G)) : Type v :=
  {e : β // G.IsLink e x y}

/-- A multigraph with finitely many actual edges has finitely many arrows between any two
vertices of its bidirected arrow family. -/
instance [Finite E(G)] (x y : V(G)) : Finite (G.BidirectedHom x y) :=
  Finite.of_injective (fun e ↦ (⟨e.val, e.property.edge_mem⟩ : E(G))) fun _ _ h ↦
    Subtype.ext (Subtype.mk.inj h)

/-- Changing the endpoints of a bidirected arrow does not change its underlying edge. -/
@[simp]
theorem BidirectedHom.fst_cast {x y x' y' : V(G)} (a : G.BidirectedHom x y)
    (hx : x = x') (hy : y = y') :
    (@Quiver.Hom.cast G.vertexSet (Quiver.mk G.BidirectedHom) x y x' y' hx hy a).val = a.val := by
  cases hx
  cases hy
  rfl

variable {G}

/-- The arrow of the bidirected arrow family given by an edge linking `x` to `y`. -/
abbrev IsLink.toBidirectedHom {e : β} {x y : α} (h : G.IsLink e x y) :
    G.BidirectedHom ⟨x, h.left_mem⟩ ⟨y, h.right_mem⟩ :=
  ⟨e, h⟩

/-- The map from bidirected arrows crossing a vertex set in the outward direction to their
underlying edges is injective. -/
theorem bidirectedHom_edge_injOn_cut (S : Set V(G)) :
    Set.InjOn (fun a : Σ x y, G.BidirectedHom x y ↦ a.2.2.val)
      {a | a.1 ∈ S ∧ a.2.1 ∉ S} := by
  rintro ⟨x, y, e, hxy⟩ ⟨hx, _⟩ ⟨x', y', e', hxy'⟩ ⟨hx', hy'⟩ (rfl : e = e')
  rcases hxy.eq_and_eq_or_eq_and_eq hxy' with ⟨h₁, h₂⟩ | ⟨h₁, -⟩
  · obtain rfl : x = x' := Subtype.ext h₁
    obtain rfl : y = y' := Subtype.ext h₂
    rfl
  · obtain rfl : x = y' := Subtype.ext h₁
    exact absurd hx hy'

namespace Walk

/-- A walk of `G` from an actual vertex, as a directed walk of the bidirected arrow family that
traverses the arrows given by the same edges in the same order. -/
def toBidirected : {x y : α} → (p : G.Walk x y) → (hx : x ∈ V(G)) →
    ArrowWalk G.BidirectedHom ⟨x, hx⟩ ⟨y, p.end_mem_vertexSet hx⟩
  | _, _, .nil, _ => ArrowWalk.nil _
  | _, _, .cons _ h p, _ =>
    ((ArrowWalk.nil _).cons h.toBidirectedHom).comp (p.toBidirected h.right_mem)

variable {x y z : α}

@[simp]
theorem toBidirected_nil (hx : x ∈ V(G)) :
    (nil : G.Walk x x).toBidirected hx = ArrowWalk.nil (Q := G.BidirectedHom) ⟨x, hx⟩ :=
  (rfl)

@[simp]
theorem toBidirected_cons {e : β} (h : G.IsLink e x y) (p : G.Walk y z) (hx : x ∈ V(G)) :
    (cons e h p).toBidirected hx =
      ((ArrowWalk.nil _).cons h.toBidirectedHom).comp (p.toBidirected h.right_mem) :=
  (rfl)

/-- The directed walk of a concatenation is the composite of the directed walks. -/
@[simp]
theorem toBidirected_append (p : G.Walk x y) (q : G.Walk y z) (hx : x ∈ V(G)) :
    (p.append q).toBidirected hx =
      (p.toBidirected hx).comp (q.toBidirected (p.end_mem_vertexSet hx)) := by
  induction p with
  | nil => rw [nil_append, toBidirected_nil]; exact (@Quiver.Path.nil_comp _ ⟨_⟩ _ _ _).symm
  | cons e h p ih =>
    rw [cons_append, toBidirected_cons, toBidirected_cons, ih]
    exact (@Quiver.Path.comp_assoc _ ⟨_⟩ _ _ _ _ _ _ _).symm

/-- The directed walk of a single edge is the single arrow given by that edge. -/
@[simp]
theorem _root_.Graph.IsLink.toBidirected_toWalk {e : β} (h : G.IsLink e x y) (hx : x ∈ V(G)) :
    h.toWalk.toBidirected hx = (ArrowWalk.nil _).cons h.toBidirectedHom := by
  rw [IsLink.toWalk_eq_cons]
  rfl

end Walk

end Graph

namespace TauCeti.ArrowWalk

open Graph

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- A directed walk of the bidirected arrow family of `G`, as a walk of `G` traversing the edges
of its arrows in the same order. -/
def toGraphWalk {x : V(G)} : {y : V(G)} → ArrowWalk G.BidirectedHom x y → G.Walk x y
  | _, @Quiver.Path.nil _ .(_) .(x) => .nil
  | _, @Quiver.Path.cons _ .(_) .(x) _ _ q a => (toGraphWalk q).append a.property.toWalk

variable {x y z : V(G)}

@[simp]
theorem toGraphWalk_nil (x : V(G)) : (nil x : ArrowWalk G.BidirectedHom x x).toGraphWalk = .nil :=
  (rfl)

@[simp]
theorem toGraphWalk_cons (q : ArrowWalk G.BidirectedHom x y) (a : G.BidirectedHom y z) :
    (q.cons a).toGraphWalk = q.toGraphWalk.append a.property.toWalk :=
  (rfl)

/-- The walk of a composite directed walk is the concatenation of the walks. -/
@[simp]
theorem toGraphWalk_comp (q : ArrowWalk G.BidirectedHom x y) (r : ArrowWalk G.BidirectedHom y z) :
    (q.comp r).toGraphWalk = q.toGraphWalk.append r.toGraphWalk := by
  induction r with
  | nil => exact (Walk.append_nil _).symm
  | cons r a ih => simp [ih, Walk.append_assoc]

end TauCeti.ArrowWalk

namespace Graph

variable {α : Type u} {β : Type v} {G : Graph α β}

namespace Walk

variable {x y z : α}

/-- Returning a walk from the bidirected arrow family recovers it. -/
@[simp]
theorem toGraphWalk_toBidirected (p : G.Walk x y) (hx : x ∈ V(G)) :
    (p.toBidirected hx).toGraphWalk = p := by
  induction p with
  | nil => rfl
  | cons e h p ih => simp [ih, IsLink.toWalk_eq_cons]

/-- Every directed walk of the bidirected arrow family is the directed walk of its walk in `G`. -/
@[simp]
theorem toBidirected_toGraphWalk {x y : V(G)} (q : ArrowWalk G.BidirectedHom x y) :
    q.toGraphWalk.toBidirected x.property = q := by
  induction q with
  | nil => rfl
  | cons q a ih =>
    rw [ArrowWalk.toGraphWalk_cons]
    simp [ih]

variable (G) in
/-- The walks of `G` between two actual vertices are the directed walks of the bidirected arrow
family between them, with the same vertex and edge sequences. -/
def bidirectedEquiv (x y : V(G)) : G.Walk x y ≃ ArrowWalk G.BidirectedHom x y where
  toFun p := p.toBidirected x.property
  invFun q := q.toGraphWalk
  left_inv p := toGraphWalk_toBidirected p x.property
  right_inv := toBidirected_toGraphWalk

@[simp]
theorem bidirectedEquiv_apply {x y : V(G)} (p : G.Walk x y) :
    bidirectedEquiv G x y p = p.toBidirected x.property :=
  (rfl)

@[simp]
theorem bidirectedEquiv_symm_apply {x y : V(G)} (q : ArrowWalk G.BidirectedHom x y) :
    (bidirectedEquiv G x y).symm q = q.toGraphWalk :=
  (rfl)

/-- Changing the endpoints of a directed walk before forgetting directions changes the endpoints
of the resulting graph walk by the underlying equalities. -/
@[simp]
theorem _root_.TauCeti.ArrowWalk.toGraphWalk_cast {x y x' y' : V(G)}
    (q : ArrowWalk G.BidirectedHom x y) (hx : x = x') (hy : y = y') :
    @TauCeti.ArrowWalk.toGraphWalk α β G x' y'
      (@Quiver.Path.cast G.vertexSet (Quiver.mk G.BidirectedHom) x y x' y' hx hy q) =
      q.toGraphWalk.copy (congrArg Subtype.val hx) (congrArg Subtype.val hy) := by
  cases hx
  cases hy
  simp

/-! ### Transport of lengths, vertices, edges, paths, and cycles -/

/-- The directed walk has the same length as the walk. -/
@[simp]
theorem length_toBidirected (p : G.Walk x y) (hx : x ∈ V(G)) :
    (p.toBidirected hx).length = p.length := by
  induction p with
  | nil => simp
  | cons e h p ih => simp [ih, add_comm]

/-- The directed walk visits the vertices of the walk in the same order. -/
@[simp]
theorem vertices_toBidirected (p : G.Walk x y) (hx : x ∈ V(G)) :
    (p.toBidirected hx).vertices.unattach = p.support := by
  induction p with
  | nil => simp
  | cons e h p ih => simp [ih]

/-- The arrows of the directed walk are the edges of the walk, in the same order. -/
@[simp]
theorem edges_toBidirected (p : G.Walk x y) (hx : x ∈ V(G)) :
    (p.toBidirected hx).arrows.map (fun a ↦ a.2.2.val) = p.edges := by
  induction p with
  | nil => simp
  | cons e h p ih => simp [ih]

/-- The directed walk is a directed path exactly when the walk is a path. -/
@[simp]
theorem isPath_toBidirected_iff (p : G.Walk x y) (hx : x ∈ V(G)) :
    (p.toBidirected hx).IsPath ↔ p.IsPath := by
  rw [ArrowWalk.isPath_def, isPath_def, ← vertices_toBidirected p hx, List.unattach,
    List.nodup_map_iff Subtype.val_injective]

/-- The directed walk of a trail traverses no arrow twice. -/
theorem IsTrail.nodup_arrows_toBidirected {p : G.Walk x y} (hp : p.IsTrail) (hx : x ∈ V(G)) :
    (p.toBidirected hx).arrows.Nodup :=
  List.Nodup.of_map (fun a ↦ a.2.2.val) <| (edges_toBidirected p hx).symm ▸ (isTrail_def p).1 hp

/-- The directed walks of two walks with no common edge have no common arrow. -/
theorem disjoint_arrows_toBidirected {x' y' : α} {p : G.Walk x y} {q : G.Walk x' y'}
    (hpq : p.edges.Disjoint q.edges) (hx : x ∈ V(G)) (hx' : x' ∈ V(G)) :
    (p.toBidirected hx).arrows.Disjoint (q.toBidirected hx').arrows := fun _ hap haq ↦
  hpq (edges_toBidirected p hx ▸ List.mem_map_of_mem hap)
    (edges_toBidirected q hx' ▸ List.mem_map_of_mem haq)

/-- A closed walk is an undirected cycle exactly when its directed walk is a directed cycle and it
traverses no edge twice. -/
theorem isCycle_iff_isCycle_toBidirected_and_isTrail (p : G.Walk x x) (hx : x ∈ V(G)) :
    p.IsCycle ↔ (p.toBidirected hx).IsCycle ∧ p.IsTrail := by
  have htail : (p.toBidirected hx).vertices.tail.Nodup ↔ p.support.tail.Nodup := by
    rw [← vertices_toBidirected p hx, List.unattach, ← List.map_tail,
      List.nodup_map_iff Subtype.val_injective]
  simp only [isCycle_def, ArrowWalk.isCycle_def, htail, length_toBidirected, Nat.pos_iff_ne_zero,
    ne_eq, length_eq_zero_iff, ← eq_nil_iff_nil, isTrail_def]
  tauto

end Walk

end Graph

namespace TauCeti.ArrowWalk

open Graph

variable {α : Type u} {β : Type v} {G : Graph α β} {x y : V(G)}

/-- The walk of a directed walk has the same length as the directed walk. -/
@[simp]
theorem length_toGraphWalk (q : ArrowWalk G.BidirectedHom x y) :
    q.toGraphWalk.length = q.length := by
  conv_rhs => rw [← Walk.toBidirected_toGraphWalk q]
  rw [Walk.length_toBidirected]

/-- The walk of a directed walk visits its vertices in the same order. -/
@[simp]
theorem support_toGraphWalk (q : ArrowWalk G.BidirectedHom x y) :
    q.toGraphWalk.support = q.vertices.unattach := by
  conv_rhs => rw [← Walk.toBidirected_toGraphWalk q]
  rw [Walk.vertices_toBidirected]

/-- The edges of the walk of a directed walk are the edges of its arrows, in the same order. -/
@[simp]
theorem edges_toGraphWalk (q : ArrowWalk G.BidirectedHom x y) :
    q.toGraphWalk.edges = q.arrows.map (fun a ↦ a.2.2.val) := by
  conv_rhs => rw [← Walk.toBidirected_toGraphWalk q]
  rw [Walk.edges_toBidirected]

/-- A point lies on the walk of a directed walk exactly when it is an actual vertex visited by the
directed walk. -/
theorem mem_support_toGraphWalk_iff (q : ArrowWalk G.BidirectedHom x y) {v : α} :
    v ∈ q.toGraphWalk.support ↔ ∃ hv : v ∈ V(G), ⟨v, hv⟩ ∈ q.vertices := by
  simp [List.mem_unattach]

/-- The walks in `G` of two directed walks are internally disjoint exactly when the directed walks
are. -/
@[simp]
theorem internallyDisjoint_toGraphWalk_iff {p q : ArrowWalk G.BidirectedHom x y} :
    p.toGraphWalk.InternallyDisjoint q.toGraphWalk ↔ p.InternallyDisjoint q := by
  rw [Walk.internallyDisjoint_def, internallyDisjoint_def]
  refine ⟨fun h v hp hq ↦ ?_, fun h v hp hq ↦ ?_⟩
  · exact (h v ((mem_support_toGraphWalk_iff _).2 ⟨v.property, hp⟩)
      ((mem_support_toGraphWalk_iff _).2 ⟨v.property, hq⟩)).imp Subtype.ext Subtype.ext
  · obtain ⟨hv, hp'⟩ := (mem_support_toGraphWalk_iff _).1 hp
    obtain ⟨_, hq'⟩ := (mem_support_toGraphWalk_iff _).1 hq
    exact (h ⟨v, hv⟩ hp' hq').imp (congrArg Subtype.val) (congrArg Subtype.val)

/-- A directed walk is determined by its walk in `G`. -/
theorem toGraphWalk_injective :
    Function.Injective (toGraphWalk : ArrowWalk G.BidirectedHom x y → G.Walk x y) :=
  (Walk.bidirectedEquiv G x y).symm.injective

/-- The walk of a directed walk is a path exactly when the directed walk is a directed path. -/
@[simp]
theorem isPath_toGraphWalk_iff (q : ArrowWalk G.BidirectedHom x y) :
    q.toGraphWalk.IsPath ↔ q.IsPath := by
  conv_rhs => rw [← Walk.toBidirected_toGraphWalk q]
  rw [Walk.isPath_toBidirected_iff]

/-- A directed cycle of the bidirected arrow family is an undirected cycle exactly when no two of
its arrows come from the same edge. -/
theorem isCycle_toGraphWalk_iff {x : V(G)} (q : ArrowWalk G.BidirectedHom x x) :
    q.toGraphWalk.IsCycle ↔ q.IsCycle ∧ (q.arrows.map fun a ↦ a.2.2.val).Nodup := by
  rw [Walk.isCycle_iff_isCycle_toBidirected_and_isTrail _ x.property, Walk.toBidirected_toGraphWalk,
    Walk.isTrail_def, edges_toGraphWalk]

end TauCeti.ArrowWalk

namespace Graph

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- Two actual vertices are reachable in `G` exactly when a directed walk of the bidirected arrow
family joins them. -/
theorem reachable_iff_nonempty_arrowWalk (x y : V(G)) :
    G.Reachable x y ↔ Nonempty (ArrowWalk G.BidirectedHom x y) := by
  rw [reachable_def, (Walk.bidirectedEquiv G x y).nonempty_congr]
  exact and_iff_right x.property

/-- Two actual vertices are reachable after deleting a set `Y` of vertices of `G` exactly when a
directed walk of the bidirected arrow family joins them avoiding `Y`. -/
theorem reachableAvoiding_bidirectedHom_iff {Y : Set α} {x y : V(G)} :
    ReachableAvoiding G.BidirectedHom (Subtype.val ⁻¹' Y) x y ↔
      (G.deleteVerts Y).Reachable x y := by
  rw [reachableAvoiding_def, reachable_deleteVerts_iff_exists_walk]
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨q.toGraphWalk, x.property, by simpa using hq⟩,
    fun ⟨p, _, hp⟩ ↦ ⟨p.toBidirected x.property, fun v hv ↦ hp v ?_⟩⟩
  rw [← Walk.vertices_toBidirected p x.property]
  exact List.mem_unattach.2 ⟨v.property, hv⟩

/-- Two actual vertices are reachable after deleting a set `E` of edges of `G` exactly when a
directed walk of the bidirected arrow family joins them using no arrow given by an edge of `E`. -/
theorem reachableWithout_bidirectedHom_iff {E : Set β} {x y : V(G)} :
    ReachableWithout {a : Σ v w, G.BidirectedHom v w | a.2.2.val ∈ E} x y ↔
      (G.deleteEdges E).Reachable x y := by
  rw [reachableWithout_def, reachable_deleteEdges_iff_exists_walk]
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨x.property, q.toGraphWalk, fun e he heE ↦ ?_⟩,
    fun ⟨_, p, hp⟩ ↦ ⟨Walk.bidirectedEquiv G x y p, fun a ha haE ↦ ?_⟩⟩
  · rw [ArrowWalk.edges_toGraphWalk, List.mem_map] at he
    obtain ⟨a, ha, rfl⟩ := he
    exact hq a ha heE
  · rw [Walk.bidirectedEquiv_apply] at ha
    exact hp _ (Walk.edges_toBidirected p x.property ▸ List.mem_map_of_mem ha) haE

/-- A set of actual vertices that the bidirected arrow family cannot avoid on its way from `x` to
`y` separates `x` from `y` in `G`. -/
theorem not_reachable_deleteVerts_map_subtype {X : Finset V(G)} {x y : V(G)}
    (h : ¬ReachableAvoiding G.BidirectedHom (X : Set V(G)) x y) :
    ¬(G.deleteVerts (X.map (Function.Embedding.subtype _) : Set α)).Reachable x y := by
  rwa [← reachableAvoiding_bidirectedHom_iff, Finset.coe_map, Function.Embedding.coe_subtype,
    Set.preimage_image_eq _ Subtype.val_injective]

/-- No arrow of the bidirected arrow family runs between vertices that no edge joins. -/
theorem isEmpty_bidirectedHom {s t : α} (hadj : ¬G.Adj s t) (hs : s ∈ V(G)) (ht : t ∈ V(G)) :
    IsEmpty (G.BidirectedHom ⟨s, hs⟩ ⟨t, ht⟩) :=
  ⟨fun e ↦ hadj ⟨e.val, e.property⟩⟩

end Graph
