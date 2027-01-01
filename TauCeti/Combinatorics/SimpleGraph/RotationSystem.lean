/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.Combinatorics.CombinatorialMap.Component
public import TauCeti.Combinatorics.CombinatorialMap.Relabelling
public import TauCeti.Combinatorics.Graph.Isomorphism.Basic
public import TauCeti.Combinatorics.SimpleGraph.Dart.Basic
public import TauCeti.Combinatorics.SimpleGraph.Maps
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Finite
import TauCeti.Data.Setoid.Basic
import TauCeti.GroupTheory.GroupAction.Closure
import TauCeti.GroupTheory.Perm.FiberSubgroup

/-!
# Rotation systems and rotation genus of simple graphs

A *rotation system* of a simple graph `G` is a permutation `σ` of its darts which preserves the
vertex at which a dart starts and moves the darts at each vertex in one cycle. Together with the
reversal of darts, `σ` is a combinatorial map `SimpleGraph.rotationMap G σ`, whose vertices are the
vertices of `G` that are not isolated and whose edges are the edges of `G`.

The *genus* `Γ(σ)` of a rotation system is read off from `G`: `2 Γ(σ) = 2 c - n + e - F`, where
`c`, `n` and `e` count the components, vertices and edges of `G`, and `F` counts the cycles of the
face permutation together with the isolated vertices. For a finite graph this is twice the total
genus of the combinatorial map, so `Γ(σ)` is a natural number. A graph has *rotation genus at most
`g`* when some rotation system has `Γ(σ) ≤ g`. The formula defines an integer for every graph,
through `Nat.card`; it is interpreted as a genus only when the graph is finite.

## Main definitions

* `SimpleGraph.IsRotationSystem`: a rotation system of a simple graph.
* `SimpleGraph.rotationMap`: the combinatorial map of a rotation.
* `SimpleGraph.rotationMapEdgeEquiv`, `SimpleGraph.IsRotationSystem.vertexEquiv`,
  `SimpleGraph.IsRotationSystem.connectedComponentEquiv`: the edges, vertices and components of
  the map in terms of the graph.
* `SimpleGraph.IsRotationSystem.multigraphIso`: the multigraph of the map is the graph restricted
  to its support.
* `SimpleGraph.twiceRotationGenus`: the integer `2 Γ(σ)`.
* `SimpleGraph.HasRotationGenusLE`: the rotation genus of a graph is at most `g`.

## Main results

* `SimpleGraph.exists_isRotationSystem`: a graph in which every vertex has countably many
  neighbours has a rotation system.
* `SimpleGraph.IsRotationSystem.twiceRotationGenus_eq_two_mul_totalGenus`: for a finite graph,
  `2 Γ(σ)` is twice the total genus of the map of `σ`, and
  `SimpleGraph.IsRotationSystem.twiceRotationGenus_eq_two_mul_genus` is the connected case.
* `SimpleGraph.IsRotationSystem.twiceRotationGenus_eq_zero_iff`: for a finite graph, `Γ(σ) = 0`
  iff every component of the map of `σ` is planar.
* `SimpleGraph.hasRotationGenusLE_zero_iff`: a finite graph has rotation genus `0` iff some
  rotation system satisfies `n - e + F = 2 c`.
* `SimpleGraph.Iso.hasRotationGenusLE_iff`: rotation genus is invariant under isomorphisms.

## References

* S. K. Lando, A. K. Zvonkin, *Graphs on Surfaces and Their Applications*, Encyclopaedia of
  Mathematical Sciences 141, Springer 2004, §1.3 (rotation systems and their faces).
-/

public section

open Equiv TauCeti

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {σ : Perm G.Dart} {d d' : G.Dart}

/-! ### Rotation systems -/

/-- A *rotation system* of a simple graph: a permutation of the darts which keeps the vertex at
which a dart starts, and under which any two darts starting at the same vertex lie in one cycle. -/
structure IsRotationSystem (G : SimpleGraph V) (σ : Perm G.Dart) : Prop where
  /-- The rotation keeps the vertex at which a dart starts. -/
  fst_apply : ∀ d, (σ d).fst = d.fst
  /-- The darts starting at a vertex form a single cycle. -/
  sameCycle : ∀ d d' : G.Dart, d.fst = d'.fst → σ.SameCycle d d'

/-- The cycles of a rotation system are the sets of darts starting at a common vertex. -/
theorem IsRotationSystem.sameCycle_iff (h : G.IsRotationSystem σ) :
    σ.SameCycle d d' ↔ d.fst = d'.fst := by
  refine ⟨?_, h.sameCycle d d'⟩
  rintro ⟨n, rfl⟩
  have hσ : σ ∈ fiberSubgroup fun x : G.Dart ↦ x.fst := mem_fiberSubgroup.2 h.fst_apply
  exact (mem_fiberSubgroup.1 (zpow_mem hσ n) d).symm

/-- A graph in which every vertex has countably many neighbours has a rotation system. -/
theorem exists_isRotationSystem (G : SimpleGraph V) [∀ v, Countable (G.neighborSet v)] :
    ∃ σ : Perm G.Dart, G.IsRotationSystem σ := by
  obtain ⟨σ, hσ, h⟩ := exists_mem_fiberSubgroup_sameCycle_iff (f := fun d : G.Dart ↦ d.fst)
    fun v ↦ Set.countable_coe_iff.1 (G.dartFstEquivNeighborSet v).injective.countable
  exact ⟨σ, mem_fiberSubgroup.1 hσ, fun d d' ↦ (h d d').2⟩

/-! ### The map of a rotation -/

/-- The combinatorial map on the darts of a simple graph with rotation `σ`, whose edge involution
is the reversal of darts. -/
def rotationMap (G : SimpleGraph V) (σ : Perm G.Dart) : CombinatorialMap G.Dart where
  σ := σ
  α := G.dartReversal
  α_involutive := G.dartReversal_involutive
  α_free := G.dartReversal_apply_ne

@[simp]
theorem rotationMap_σ : (G.rotationMap σ).σ = σ := (rfl)

@[simp]
theorem rotationMap_α : (G.rotationMap σ).α = G.dartReversal := (rfl)

/-- Two darts give the same edge of the map of a rotation iff they give the same edge of the
graph. -/
@[simp]
theorem edgeOf_rotationMap_eq_iff :
    (G.rotationMap σ).edgeOf d = (G.rotationMap σ).edgeOf d' ↔ d.edge = d'.edge := by
  rw [CombinatorialMap.edgeOf_eq_edgeOf_iff, rotationMap_α, dartReversal_apply,
    dart_edge_eq_iff, eq_comm, Dart.eq_symm_comm]

/-- The edges of the map of a rotation are the edges of the graph. -/
noncomputable def rotationMapEdgeEquiv (G : SimpleGraph V) (σ : Perm G.Dart) :
    (G.rotationMap σ).Edge ≃ G.edgeSet :=
  Setoid.surjectiveKerEqEquiv _ ⟨fun d : G.Dart ↦ ⟨d.edge, d.edge_mem⟩, by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v => exact ⟨⟨(u, v), he⟩, rfl⟩,
    Setoid.ext fun d d' ↦ by
      rw [Setoid.ker_def, Subtype.mk_eq_mk, ← edgeOf_rotationMap_eq_iff (σ := σ),
        CombinatorialMap.edgeOf_def, CombinatorialMap.edgeOf_def, Quotient.eq]⟩

@[simp]
theorem coe_rotationMapEdgeEquiv_edgeOf (d : G.Dart) :
    (G.rotationMapEdgeEquiv σ ((G.rotationMap σ).edgeOf d) : Sym2 V) = d.edge := by
  rw [CombinatorialMap.edgeOf_def, rotationMapEdgeEquiv, Setoid.surjectiveKerEqEquiv_apply_mk]

/-- The map of a rotation has the edges of the graph. -/
@[simp]
theorem edgeCount_rotationMap : (G.rotationMap σ).edgeCount = Nat.card G.edgeSet := by
  rw [← CombinatorialMap.natCard_edge]
  exact Nat.card_congr (G.rotationMapEdgeEquiv σ)

/-- The faces of the map of a rotation are the cycles of the rotation composed with the reversal
of darts. -/
theorem faceCount_rotationMap :
    (G.rotationMap σ).faceCount = orbitCount (σ * G.dartReversal) := by
  rw [CombinatorialMap.faceCount_def, CombinatorialMap.facePerm_def, rotationMap_σ, rotationMap_α]

private lemma edgeSet_induce_ofSimpleGraph_support (G : SimpleGraph V) :
    ((Graph.ofSimpleGraph G).induce G.support).edgeSet = G.edgeSet := by
  ext e
  rw [Graph.edgeSet_induce]
  refine ⟨fun ⟨_, _, h, _⟩ ↦ h.2, fun he ↦ ?_⟩
  induction e using Sym2.ind with
  | _ u v => exact ⟨u, v, ⟨rfl, he⟩, ⟨v, he⟩, ⟨u, he.symm⟩⟩

namespace IsRotationSystem

/-- Two darts start at the same vertex of the map of a rotation system iff they start at the same
vertex of the graph. -/
@[simp]
theorem vertexOf_rotationMap_eq_iff (h : G.IsRotationSystem σ) :
    (G.rotationMap σ).vertexOf d = (G.rotationMap σ).vertexOf d' ↔ d.fst = d'.fst := by
  rw [CombinatorialMap.vertexOf_eq_vertexOf_iff, rotationMap_σ, h.sameCycle_iff]

/-- The vertices of the map of a rotation system are the vertices of the graph that are not
isolated. -/
noncomputable def vertexEquiv (h : G.IsRotationSystem σ) :
    (G.rotationMap σ).Vertex ≃ G.support :=
  Setoid.surjectiveKerEqEquiv _ ⟨fun d : G.Dart ↦ ⟨d.fst, G.mem_support.2 ⟨d.snd, d.adj⟩⟩, by
    rintro ⟨v, hv⟩
    obtain ⟨w, hw⟩ := G.mem_support.1 hv
    exact ⟨⟨(v, w), hw⟩, rfl⟩,
    Setoid.ext fun d d' ↦ by
      rw [Setoid.ker_def, Subtype.mk_eq_mk, ← h.vertexOf_rotationMap_eq_iff,
        CombinatorialMap.vertexOf_def, CombinatorialMap.vertexOf_def, Quotient.eq]⟩

@[simp]
theorem coe_vertexEquiv_vertexOf (h : G.IsRotationSystem σ) (d : G.Dart) :
    (h.vertexEquiv ((G.rotationMap σ).vertexOf d) : V) = d.fst := by
  rw [CombinatorialMap.vertexOf_def, vertexEquiv, Setoid.surjectiveKerEqEquiv_apply_mk]

/-- The map of a rotation system has as many vertices as the graph has vertices that are not
isolated. -/
theorem vertexCount_rotationMap (h : G.IsRotationSystem σ) :
    (G.rotationMap σ).vertexCount = G.support.ncard := by
  rw [← CombinatorialMap.natCard_vertex, ← Nat.card_coe_set_eq]
  exact Nat.card_congr h.vertexEquiv

/-- An edge of the map of a rotation system links two of its vertices iff the edge of the graph
joins the corresponding vertices. -/
theorem isLink_rotationMap_iff (h : G.IsRotationSystem σ) {a b : G.Dart} :
    (G.rotationMap σ).multigraph.IsLink ((G.rotationMap σ).edgeOf d)
      ((G.rotationMap σ).vertexOf a) ((G.rotationMap σ).vertexOf b) ↔ d.edge = s(a.fst, b.fst) := by
  rw [((G.rotationMap σ).isLink_edgeOf d).isLink_iff, show d.edge = s(d.fst, d.snd) from rfl,
    Sym2.eq_iff]
  simp only [h.vertexOf_rotationMap_eq_iff, rotationMap_α, dartReversal_apply, Dart.symm_toProd,
    Prod.fst_swap]

/-- Through the vertex and edge equivalences, the links of the multigraph of a rotation system are
those of the graph restricted to its support. -/
theorem isLink_induce_support_iff (h : G.IsRotationSystem σ) (e : (G.rotationMap σ).Edge)
    (x y : (G.rotationMap σ).Vertex) :
    ((Graph.ofSimpleGraph G).induce G.support).IsLink (G.rotationMapEdgeEquiv σ e)
      (h.vertexEquiv x) (h.vertexEquiv y) ↔ (G.rotationMap σ).multigraph.IsLink e x y := by
  obtain ⟨d, rfl⟩ := (G.rotationMap σ).edgeOf_surjective e
  obtain ⟨a, rfl⟩ := (G.rotationMap σ).vertexOf_surjective x
  obtain ⟨b, rfl⟩ := (G.rotationMap σ).vertexOf_surjective y
  rw [h.isLink_rotationMap_iff, Graph.induce_isLink, Graph.ofSimpleGraph_isLink,
    coe_rotationMapEdgeEquiv_edgeOf, h.coe_vertexEquiv_vertexOf, h.coe_vertexEquiv_vertexOf]
  exact ⟨fun hl ↦ hl.1.1, fun he ↦ ⟨⟨he, d.edge_mem⟩, G.mem_support.2 ⟨_, a.adj⟩,
    G.mem_support.2 ⟨_, b.adj⟩⟩⟩

/-- The multigraph of the map of a rotation system is isomorphic to the graph restricted to its
support. -/
noncomputable def multigraphIso (h : G.IsRotationSystem σ) :
    Graph.Iso (G.rotationMap σ).multigraph ((Graph.ofSimpleGraph G).induce G.support) where
  vertexEquiv := (Equiv.subtypeUnivEquiv fun _ ↦ by simp).trans h.vertexEquiv
  edgeEquiv := (Equiv.subtypeUnivEquiv fun _ ↦ by simp).trans <|
    (G.rotationMapEdgeEquiv σ).trans <| Equiv.subtypeEquivRight fun e ↦
      (Set.ext_iff.1 (edgeSet_induce_ofSimpleGraph_support G) e).symm
  map_isLink_iff e x y := h.isLink_induce_support_iff e.val x.val y.val

@[simp]
theorem coe_multigraphIso_vertexEquiv (h : G.IsRotationSystem σ)
    (x : (G.rotationMap σ).multigraph.vertexSet) :
    (h.multigraphIso.vertexEquiv x : V) = h.vertexEquiv x := (rfl)

@[simp]
theorem coe_multigraphIso_edgeEquiv (h : G.IsRotationSystem σ)
    (e : (G.rotationMap σ).multigraph.edgeSet) :
    (h.multigraphIso.edgeEquiv e : Sym2 V) = G.rotationMapEdgeEquiv σ e := (rfl)

/-- Two darts lie in the same component of the map of a rotation system iff their vertices are
joined by a walk. -/
theorem componentOf_rotationMap_eq_iff (h : G.IsRotationSystem σ) :
    (G.rotationMap σ).componentOf d = (G.rotationMap σ).componentOf d' ↔
      G.Reachable d.fst d'.fst := by
  constructor
  · intro hdd'
    obtain ⟨⟨g, hg⟩, rfl⟩ := (G.rotationMap σ).componentOf_eq_componentOf_iff.1 hdd'
    rw [← CombinatorialMap.closure_pair_eq_cartographicGroup] at hg
    refine ConnectedComponent.eq.1 <|
      apply_eq_of_mem_closure (f := fun x : G.Dart ↦ G.connectedComponentMk x.fst) ?_ hg d'
    rintro τ (hτ | hτ) x
    · rw [hτ, rotationMap_σ, Perm.smul_def, h.fst_apply]
    · rw [hτ, rotationMap_α, Perm.smul_def, dartReversal_apply, Dart.symm_toProd, Prod.fst_swap]
      exact ConnectedComponent.sound x.adj.symm.reachable
  · intro hdd'
    refine hdd'.imp_of_adj (p := fun v ↦ ∀ y : G.Dart, y.fst = v →
      (G.rotationMap σ).componentOf d = (G.rotationMap σ).componentOf y)
      (fun u w huw hu y hy ↦ ?_) (fun y hy ↦ ?_) d' rfl
    · let z : G.Dart := ⟨(u, w), huw⟩
      calc (G.rotationMap σ).componentOf d = (G.rotationMap σ).componentOf z := hu z rfl
        _ = (G.rotationMap σ).componentOf z.symm := by
          simpa only [rotationMap_α, dartReversal_apply] using
            ((G.rotationMap σ).componentOf_α z).symm
        _ = (G.rotationMap σ).componentOf y :=
          CombinatorialMap.componentOf_eq_of_vertexOf_eq _
            (h.vertexOf_rotationMap_eq_iff.2 hy.symm)
    · exact CombinatorialMap.componentOf_eq_of_vertexOf_eq _
        (h.vertexOf_rotationMap_eq_iff.2 hy.symm)

/-- The components of the map of a rotation system are the components of the graph with at least
two vertices. -/
noncomputable def connectedComponentEquiv (h : G.IsRotationSystem σ) :
    (G.rotationMap σ).ConnectedComponent ≃ {C : G.ConnectedComponent // C.supp.Nontrivial} :=
  Setoid.surjectiveKerEqEquiv _ ⟨fun d : G.Dart ↦ ⟨G.connectedComponentMk d.fst,
    nontrivial_supp_connectedComponentMk_iff.2 (G.mem_support.2 ⟨d.snd, d.adj⟩)⟩, by
    rintro ⟨C, hC⟩
    induction C using ConnectedComponent.ind with
    | _ v =>
      obtain ⟨w, hw⟩ := G.mem_support.1 (nontrivial_supp_connectedComponentMk_iff.1 hC)
      exact ⟨⟨(v, w), hw⟩, rfl⟩,
    Setoid.ext fun d d' ↦ by
      rw [Setoid.ker_def, Subtype.mk_eq_mk, ConnectedComponent.eq,
        ← h.componentOf_rotationMap_eq_iff, CombinatorialMap.componentOf_def,
        CombinatorialMap.componentOf_def, Quotient.eq'']⟩

@[simp]
theorem coe_connectedComponentEquiv_componentOf (h : G.IsRotationSystem σ) (d : G.Dart) :
    (h.connectedComponentEquiv ((G.rotationMap σ).componentOf d) : G.ConnectedComponent) =
      G.connectedComponentMk d.fst := by
  rw [CombinatorialMap.componentOf_def, connectedComponentEquiv]
  exact congrArg Subtype.val (Setoid.surjectiveKerEqEquiv_apply_mk _ _ d)

/-- The components of a graph are those of the map of a rotation system, together with the
isolated vertices. -/
theorem natCard_connectedComponent_rotationMap_add_ncard_isIsolated
    [Finite G.ConnectedComponent] (h : G.IsRotationSystem σ) :
    Nat.card (G.rotationMap σ).ConnectedComponent + {v | G.IsIsolated v}.ncard =
      Nat.card G.ConnectedComponent := by
  classical
  have hiso : {v | G.IsIsolated v} = G.supportᶜ := Set.ext fun v ↦ by simp
  rw [hiso, ← Nat.card_coe_set_eq, Nat.card_congr h.connectedComponentEquiv,
    Nat.card_congr G.complSupportEquivConnectedComponent, ← Nat.card_sum,
    Nat.card_congr (Equiv.sumCompl _)]

/-- The map of a rotation system of a connected graph with an edge is connected. -/
theorem isConnected_rotationMap (h : G.IsRotationSystem σ) (hG : G.Preconnected)
    (he : G.edgeSet.Nonempty) : (G.rotationMap σ).IsConnected := by
  obtain ⟨e, he⟩ := he
  induction e using Sym2.ind with
  | _ u v =>
    exact (CombinatorialMap.isConnected_iff_componentOf_eq _).2
      ⟨⟨⟨(u, v), he⟩⟩, fun d d' ↦ h.componentOf_rotationMap_eq_iff.2 (hG _ _)⟩

end IsRotationSystem

/-! ### Rotation genus -/

/-- The integer `2 c - n + e - F`, where `c`, `n` and `e` count the components, vertices and edges
of the graph, and `F` counts the cycles of the face permutation together with the isolated
vertices. For a rotation system of a finite graph it is twice the genus `Γ(σ)`, the total genus of
`SimpleGraph.rotationMap`; for an infinite graph the counts are taken by `Nat.card`. -/
noncomputable def twiceRotationGenus (G : SimpleGraph V) (σ : Perm G.Dart) : ℤ :=
  2 * (Nat.card G.ConnectedComponent : ℤ) - Nat.card V + G.edgeSet.ncard -
    (orbitCount (σ * G.dartReversal) + {v | G.IsIsolated v}.ncard)

theorem twiceRotationGenus_def (G : SimpleGraph V) (σ : Perm G.Dart) :
    G.twiceRotationGenus σ =
      2 * (Nat.card G.ConnectedComponent : ℤ) - Nat.card V + G.edgeSet.ncard -
        (orbitCount (σ * G.dartReversal) + {v | G.IsIsolated v}.ncard) := (rfl)

/-- A simple graph has *rotation genus at most `g`* when some rotation system `σ` has
`Γ(σ) ≤ g`. -/
def HasRotationGenusLE (G : SimpleGraph V) (g : ℕ) : Prop :=
  ∃ σ : Perm G.Dart, G.IsRotationSystem σ ∧ G.twiceRotationGenus σ ≤ 2 * g

theorem hasRotationGenusLE_iff {g : ℕ} : G.HasRotationGenusLE g ↔
    ∃ σ : Perm G.Dart, G.IsRotationSystem σ ∧ G.twiceRotationGenus σ ≤ 2 * g := Iff.rfl

/-- A bound on the rotation genus can be increased. -/
theorem HasRotationGenusLE.mono {g g' : ℕ} (h : G.HasRotationGenusLE g) (hg : g ≤ g') :
    G.HasRotationGenusLE g' := by
  obtain ⟨σ, hσ, hle⟩ := h
  exact ⟨σ, hσ, hle.trans (by omega)⟩

/-- A graph in which every vertex has countably many neighbours, in particular a finite graph, has
rotation genus at most some `g`. -/
theorem exists_hasRotationGenusLE (G : SimpleGraph V) [∀ v, Countable (G.neighborSet v)] :
    ∃ g, G.HasRotationGenusLE g := by
  obtain ⟨σ, hσ⟩ := G.exists_isRotationSystem
  exact ⟨(G.twiceRotationGenus σ).toNat, σ, hσ, by omega⟩

namespace IsRotationSystem

variable [Finite V]

/-- **The genus of a rotation system of a finite graph is the total genus of its map.** -/
theorem twiceRotationGenus_eq_two_mul_totalGenus (h : G.IsRotationSystem σ) :
    G.twiceRotationGenus σ = 2 * ((G.rotationMap σ).totalGenus : ℤ) := by
  have hc := h.natCard_connectedComponent_rotationMap_add_ncard_isIsolated
  have hv := h.vertexCount_rotationMap
  have hs : G.support.ncard + {v | G.IsIsolated v}.ncard = Nat.card V := by
    have hiso : {v | G.IsIsolated v} = G.supportᶜ := Set.ext fun v ↦ by simp
    rw [hiso, Set.ncard_add_ncard_compl]
  have he : G.edgeSet.ncard = (G.rotationMap σ).edgeCount := by
    rw [edgeCount_rotationMap, Nat.card_coe_set_eq]
  simp only [twiceRotationGenus_def, CombinatorialMap.two_mul_totalGenus,
    CombinatorialMap.eulerChar_eq_vertexCount_sub_edgeCount_add_faceCount,
    ← faceCount_rotationMap, he]
  omega

/-- For a rotation system of a finite connected graph with an edge, `2 Γ(σ)` is twice the genus of
its map. -/
theorem twiceRotationGenus_eq_two_mul_genus (h : G.IsRotationSystem σ) (hG : G.Preconnected)
    (he : G.edgeSet.Nonempty) :
    G.twiceRotationGenus σ = 2 * ((G.rotationMap σ).genus : ℤ) := by
  rw [h.twiceRotationGenus_eq_two_mul_totalGenus,
    (h.isConnected_rotationMap hG he).totalGenus_eq_genus]

/-- The genus of a rotation system of a finite graph is nonnegative. -/
theorem twiceRotationGenus_nonneg (h : G.IsRotationSystem σ) : 0 ≤ G.twiceRotationGenus σ := by
  rw [h.twiceRotationGenus_eq_two_mul_totalGenus]
  positivity

/-- A rotation system of a finite graph has genus `0` iff every component of its map is
planar. -/
theorem twiceRotationGenus_eq_zero_iff (h : G.IsRotationSystem σ) :
    G.twiceRotationGenus σ = 0 ↔ ∀ c, ((G.rotationMap σ).component c).IsPlanar := by
  rw [h.twiceRotationGenus_eq_two_mul_totalGenus,
    ← (G.rotationMap σ).totalGenus_eq_zero_iff]
  omega

end IsRotationSystem

/-- A finite graph has rotation genus `0` iff some rotation system satisfies Euler's equality
`n - e + F = 2 c`, where `F` counts the faces together with the isolated vertices. -/
theorem hasRotationGenusLE_zero_iff [Finite V] : G.HasRotationGenusLE 0 ↔
    ∃ σ : Perm G.Dart, G.IsRotationSystem σ ∧
      (Nat.card V : ℤ) - G.edgeSet.ncard +
          (orbitCount (σ * G.dartReversal) + {v | G.IsIsolated v}.ncard) =
        2 * Nat.card G.ConnectedComponent := by
  refine hasRotationGenusLE_iff.trans <| exists_congr fun σ ↦ and_congr_right fun h ↦ ?_
  have := h.twiceRotationGenus_nonneg
  rw [twiceRotationGenus_def] at this ⊢
  omega

/-- A finite graph has rotation genus at most `g` iff the map of some rotation system has total
genus at most `g`. -/
theorem hasRotationGenusLE_iff_exists_totalGenus_le [Finite V] {g : ℕ} :
    G.HasRotationGenusLE g ↔
      ∃ σ : Perm G.Dart, G.IsRotationSystem σ ∧ (G.rotationMap σ).totalGenus ≤ g := by
  refine exists_congr fun σ ↦ and_congr_right fun h ↦ ?_
  rw [h.twiceRotationGenus_eq_two_mul_totalGenus]
  omega

/-! ### Isomorphisms of graphs -/

namespace Iso

variable (e : G ≃g H)

/-- Transporting a rotation along an isomorphism relabels its map. -/
@[simp]
theorem rotationMap_permCongr (σ : Perm G.Dart) :
    H.rotationMap (e.dartEquiv.permCongr σ) = (G.rotationMap σ).transport e.dartEquiv :=
  CombinatorialMap.ext (by simp only [rotationMap_σ, CombinatorialMap.transport_σ])
    (by simp only [rotationMap_α, CombinatorialMap.transport_α, permCongr_dartReversal])

/-- An isomorphism carries rotation systems to rotation systems. -/
theorem isRotationSystem_permCongr {σ : Perm G.Dart} (h : G.IsRotationSystem σ) :
    H.IsRotationSystem (e.dartEquiv.permCongr σ) where
  fst_apply d := by
    rw [Equiv.permCongr_apply, fst_dartEquiv_apply, h.fst_apply, dartEquiv_symm,
      fst_dartEquiv_apply, e.apply_symm_apply]
  sameCycle d d' hd := by
    rw [Perm.sameCycle_permCongr_iff]
    refine h.sameCycle _ _ ?_
    rw [dartEquiv_symm, fst_dartEquiv_apply, fst_dartEquiv_apply, hd]

/-- An isomorphism preserves the genus of a rotation. -/
@[simp]
theorem twiceRotationGenus_permCongr (σ : Perm G.Dart) :
    H.twiceRotationGenus (e.dartEquiv.permCongr σ) = G.twiceRotationGenus σ := by
  have hI : {v | H.IsIsolated v}.ncard = {v | G.IsIsolated v}.ncard := by
    have hiso : {v | H.IsIsolated v} = e '' {v | G.IsIsolated v} := by
      ext w
      obtain ⟨v, rfl⟩ := e.surjective w
      simp only [e.injective.mem_set_image, Set.mem_ofPred_eq, IsIsolated, e.surjective.forall,
        e.map_adj_iff]
    rw [hiso, Set.ncard_image_of_injective _ e.injective]
  have hF : orbitCount (e.dartEquiv.permCongr σ * H.dartReversal) =
      orbitCount (σ * G.dartReversal) := by
    rw [← e.permCongr_dartReversal, ← Equiv.permCongrHom_coe, ← map_mul, Equiv.permCongrHom_coe,
      orbitCount_permCongr]
  have hC : Nat.card H.ConnectedComponent = Nat.card G.ConnectedComponent :=
    (Nat.card_congr e.connectedComponentEquiv).symm
  have hV : Nat.card W = Nat.card V := (Nat.card_congr e.toEquiv).symm
  have hE : H.edgeSet.ncard = G.edgeSet.ncard := (Set.ncard_congr' e.mapEdgeSet).symm
  simp only [twiceRotationGenus_def, hI, hF, hC, hV, hE]

/-- Rotation genus at most `g` is invariant under isomorphisms of graphs. -/
theorem hasRotationGenusLE_iff (e : G ≃g H) {g : ℕ} :
    G.HasRotationGenusLE g ↔ H.HasRotationGenusLE g := by
  constructor
  · rintro ⟨σ, hσ, hle⟩
    exact ⟨_, e.isRotationSystem_permCongr hσ, by simpa using hle⟩
  · rintro ⟨σ, hσ, hle⟩
    exact ⟨_, e.symm.isRotationSystem_permCongr hσ, by simpa using hle⟩

end Iso

end SimpleGraph
