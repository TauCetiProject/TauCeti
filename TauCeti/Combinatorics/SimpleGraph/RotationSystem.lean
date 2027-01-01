/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.Combinatorics.CombinatorialMap.Component
public import TauCeti.Combinatorics.CombinatorialMap.Relabelling
import TauCeti.Combinatorics.SimpleGraph.Dart.Basic
import TauCeti.GroupTheory.GroupAction.Closure
import TauCeti.GroupTheory.Perm.OrbitCount.Basic

/-!
# Rotation systems and rotation genus of simple graphs

A *rotation system* of a simple graph `G` is a permutation `σ` of its darts which preserves the
vertex at which a dart starts and moves the darts at each vertex in one cycle. Together with the
reversal of darts, `σ` is a combinatorial map `SimpleGraph.rotationMap G σ`, whose vertices are the
vertices of `G` that are not isolated and whose edges are the edges of `G`.

The *genus* `Γ(σ)` of a rotation system is read off from `G`: `2 Γ(σ) = 2 c - n + e - F`, where
`c`, `n` and `e` count the components, vertices and edges of `G`, and `F` counts the cycles of the
face permutation together with the isolated vertices. This is twice the total genus of the
combinatorial map, so `Γ(σ)` is a natural number. A graph has *rotation genus at most `g`* when
some rotation system has `Γ(σ) ≤ g`.

## Main definitions

* `SimpleGraph.dartReversal`: the reversal of darts, as a permutation.
* `SimpleGraph.IsRotationSystem`: a rotation system of a simple graph.
* `SimpleGraph.rotationMap`: the combinatorial map of a rotation.
* `SimpleGraph.twiceRotationGenus`: the integer `2 Γ(σ)`.
* `SimpleGraph.HasRotationGenusLE`: the rotation genus of a graph is at most `g`.

## Main results

* `SimpleGraph.exists_isRotationSystem`: a graph in which every vertex has countably many
  neighbours has a rotation system.
* `SimpleGraph.IsRotationSystem.twiceRotationGenus_eq_two_mul_totalGenus`: for a finite graph,
  `2 Γ(σ)` is twice the total genus of the map of `σ`.
* `SimpleGraph.IsRotationSystem.twiceRotationGenus_eq_zero_iff`: `Γ(σ) = 0` iff every component of
  the map of `σ` is planar.
* `SimpleGraph.Iso.hasRotationGenusLE_iff`: the rotation genus is invariant under isomorphisms.

## References

* S. K. Lando, A. K. Zvonkin, *Graphs on Surfaces and Their Applications*, Encyclopaedia of
  Mathematical Sciences 141, Springer 2004, §1.3 (rotation systems and their faces).
-/

public section

open Equiv TauCeti

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {σ : Perm G.Dart} {d d' : G.Dart}

/-! ### Rotation systems -/

/-- The reversal of the darts of a simple graph, as a permutation. -/
def dartReversal (G : SimpleGraph V) : Perm G.Dart :=
  Dart.symm_involutive.toPerm _

@[simp]
theorem dartReversal_apply (d : G.Dart) : G.dartReversal d = d.symm := (rfl)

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
  refine ⟨fun hdd' ↦ ?_, h.sameCycle d d'⟩
  exact Perm.sameCycle_one.1 <| hdd'.map_of_forall_sameCycle_apply (π := 1)
    (g := fun x : G.Dart ↦ x.fst) fun x ↦ Perm.sameCycle_one.2 (h.fst_apply x).symm

/-- A graph in which every vertex has countably many neighbours has a rotation system. -/
theorem exists_isRotationSystem (G : SimpleGraph V) [∀ v, Countable (G.neighborSet v)] :
    ∃ σ : Perm G.Dart, G.IsRotationSystem σ := by
  have hs (v : V) : {d : G.Dart | d.fst = v}.Countable :=
    Set.countable_coe_iff.1 (G.dartFstEquivNeighborSet v).injective.countable
  -- Choose a cycle on the darts at each vertex, and let each dart move along the cycle of its
  -- vertex.
  choose f hf _ using fun v ↦ (hs v).exists_cycleOn
  have hp (v : V) (x : G.Dart) : (f v x).fst = v ↔ x.fst = v := (hf v).apply_mem_iff
  have hmem (d : G.Dart) : (f d.fst d).fst = d.fst := (hp _ d).2 rfl
  have hmem' (d : G.Dart) : ((f d.fst)⁻¹ d).fst = d.fst := (hf d.fst).inv.1.mapsTo rfl
  let σ : Perm G.Dart :=
    { toFun := fun d ↦ f d.fst d
      invFun := fun d ↦ (f d.fst)⁻¹ d
      left_inv := fun d ↦ by
        change (f (f d.fst d).fst)⁻¹ (f d.fst d) = d
        rw [hmem d]
        exact (f d.fst).symm_apply_apply d
      right_inv := fun d ↦ by
        change f ((f d.fst)⁻¹ d).fst ((f d.fst)⁻¹ d) = d
        rw [hmem' d]
        exact (f d.fst).apply_symm_apply d }
  refine ⟨σ, hmem, fun d d' h ↦ ?_⟩
  let x : {x : G.Dart // x.fst = d.fst} := ⟨d, rfl⟩
  let y : {x : G.Dart // x.fst = d.fst} := ⟨d', h.symm⟩
  have hc : ((f d.fst).subtypePerm (hp d.fst)).SameCycle x y :=
    Perm.sameCycle_subtypePerm.2 ((hf d.fst).2 x.property y.property)
  refine hc.map_of_forall_sameCycle_apply (g := Subtype.val) fun ⟨x, hx⟩ ↦ ?_
  have hσ : σ x = f d.fst x := congrArg (f · x) hx
  change σ.SameCycle x (f d.fst x)
  rw [← hσ, Perm.sameCycle_apply_right]

/-! ### The map of a rotation -/

/-- The combinatorial map on the darts of a simple graph with rotation `σ`, whose edge involution
is the reversal of darts. -/
def rotationMap (G : SimpleGraph V) (σ : Perm G.Dart) : CombinatorialMap G.Dart where
  σ := σ
  α := G.dartReversal
  α_involutive d := by simp
  α_free d := by simp [Dart.symm_ne]

@[simp]
theorem rotationMap_σ : (G.rotationMap σ).σ = σ := (rfl)

@[simp]
theorem rotationMap_α : (G.rotationMap σ).α = G.dartReversal := (rfl)

/-- Two darts give the same edge of the map of a rotation iff they give the same edge of the
graph. -/
theorem edgeOf_rotationMap_eq_iff :
    (G.rotationMap σ).edgeOf d = (G.rotationMap σ).edgeOf d' ↔ d.edge = d'.edge := by
  rw [CombinatorialMap.edgeOf_eq_edgeOf_iff, rotationMap_α, dartReversal_apply,
    dart_edge_eq_iff, eq_comm, Dart.eq_symm_comm]

/-- The map of a rotation has the edges of the graph. -/
@[simp]
theorem edgeCount_rotationMap : (G.rotationMap σ).edgeCount = Nat.card G.edgeSet := by
  let f (d : G.Dart) : G.edgeSet := ⟨d.edge, d.edge_mem⟩
  have hf : Function.Surjective f := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v => exact ⟨⟨(u, v), he⟩, rfl⟩
  rw [← CombinatorialMap.natCard_edge]
  refine Nat.card_congr <| (Quotient.congrRight fun d d' ↦ ?_).trans
    (Setoid.quotientKerEquivOfSurjective f hf)
  rw [← Quotient.eq, ← CombinatorialMap.edgeOf_def, ← CombinatorialMap.edgeOf_def,
    edgeOf_rotationMap_eq_iff, Setoid.ker_def]
  exact Subtype.mk_eq_mk.symm

/-- The faces of the map of a rotation are the cycles of the rotation composed with the reversal
of darts. -/
theorem faceCount_rotationMap :
    (G.rotationMap σ).faceCount = orbitCount (σ * G.dartReversal) := by
  rw [CombinatorialMap.faceCount_def, CombinatorialMap.facePerm_def, rotationMap_σ, rotationMap_α]

namespace IsRotationSystem

/-- Two darts start at the same vertex of the map of a rotation system iff they start at the same
vertex of the graph. -/
theorem vertexOf_rotationMap_eq_iff (h : G.IsRotationSystem σ) :
    (G.rotationMap σ).vertexOf d = (G.rotationMap σ).vertexOf d' ↔ d.fst = d'.fst := by
  rw [CombinatorialMap.vertexOf_eq_vertexOf_iff, rotationMap_σ, h.sameCycle_iff]

/-- The vertices of the map of a rotation system are the vertices of the graph that are not
isolated. -/
theorem vertexCount_rotationMap (h : G.IsRotationSystem σ) :
    (G.rotationMap σ).vertexCount = G.support.ncard := by
  let f (d : G.Dart) : G.support := ⟨d.fst, G.mem_support.2 ⟨d.snd, d.adj⟩⟩
  have hf : Function.Surjective f := by
    rintro ⟨v, hv⟩
    obtain ⟨w, hw⟩ := G.mem_support.1 hv
    exact ⟨⟨(v, w), hw⟩, rfl⟩
  rw [← CombinatorialMap.natCard_vertex, ← Nat.card_coe_set_eq]
  refine Nat.card_congr <| (Quotient.congrRight fun d d' ↦ ?_).trans
    (Setoid.quotientKerEquivOfSurjective f hf)
  rw [← Quotient.eq, ← CombinatorialMap.vertexOf_def, ← CombinatorialMap.vertexOf_def,
    h.vertexOf_rotationMap_eq_iff, Setoid.ker_def]
  exact Subtype.mk_eq_mk.symm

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
    rintro _ (rfl | rfl) x
    · exact congrArg _ (h.fst_apply x)
    · exact ConnectedComponent.sound x.adj.symm.reachable
  · rintro ⟨p⟩
    suffices ∀ {u v : V} (_ : G.Walk u v) (x y : G.Dart), x.fst = u → y.fst = v →
        (G.rotationMap σ).componentOf x = (G.rotationMap σ).componentOf y from
      this p d d' rfl rfl
    intro u v p
    induction p with
    | nil =>
      intro x y hx hy
      exact CombinatorialMap.componentOf_eq_of_vertexOf_eq _
        (h.vertexOf_rotationMap_eq_iff.2 (hx.trans hy.symm))
    | @cons u w v huw _ ih =>
      intro x y hx hy
      let z : G.Dart := ⟨(u, w), huw⟩
      calc (G.rotationMap σ).componentOf x = (G.rotationMap σ).componentOf z :=
            CombinatorialMap.componentOf_eq_of_vertexOf_eq _ (h.vertexOf_rotationMap_eq_iff.2 hx)
        _ = (G.rotationMap σ).componentOf z.symm :=
            ((G.rotationMap σ).componentOf_α z).symm
        _ = (G.rotationMap σ).componentOf y := ih z.symm y rfl hy

/-- The components of a finite graph are those of the map of a rotation system, together with the
isolated vertices. -/
theorem natCard_connectedComponent_rotationMap_add_ncard_isIsolated [Finite V]
    (h : G.IsRotationSystem σ) :
    Nat.card (G.rotationMap σ).ConnectedComponent + {v | G.IsIsolated v}.ncard =
      Nat.card G.ConnectedComponent := by
  have hiso {u v : V} (hu : G.IsIsolated u) (huv : G.Reachable u v) : u = v := by
    obtain ⟨p⟩ := huv
    cases p with
    | nil => rfl
    | cons hadj _ => exact absurd hadj (hu _)
  let F : (G.rotationMap σ).ConnectedComponent ⊕ {v | G.IsIsolated v} → G.ConnectedComponent :=
    Sum.elim (fun c ↦ G.connectedComponentMk c.out.fst) fun v ↦ G.connectedComponentMk v
  have hF : Function.Bijective F := by
    constructor
    · rintro (c | ⟨u, hu⟩) (c' | ⟨v, hv⟩) hcc'
      all_goals replace hcc' := ConnectedComponent.exact hcc'
      · rw [← h.componentOf_rotationMap_eq_iff (σ := σ), CombinatorialMap.componentOf_out,
          CombinatorialMap.componentOf_out] at hcc'
        rw [hcc']
      · exact absurd c.out.adj ((hiso hv hcc'.symm) ▸ hv _)
      · exact absurd c'.out.adj ((hiso hu hcc') ▸ hu _)
      · obtain rfl := hiso hu hcc'
        rfl
    · intro c
      induction c using ConnectedComponent.ind with
      | _ v =>
        by_cases hv : G.IsIsolated v
        · exact ⟨.inr ⟨v, hv⟩, rfl⟩
        obtain ⟨w, hw⟩ := exists_adj_iff_not_isIsolated.2 hv
        let z : G.Dart := ⟨(v, w), hw⟩
        refine ⟨.inl ((G.rotationMap σ).componentOf z), ConnectedComponent.sound ?_⟩
        exact h.componentOf_rotationMap_eq_iff.1 (CombinatorialMap.componentOf_out _ _)
  rw [← Nat.card_eq_of_bijective F hF, Nat.card_sum, Nat.card_coe_set_eq]

end IsRotationSystem

/-! ### Rotation genus -/

/-- Twice the genus `Γ(σ)` of a rotation system `σ`: `2 c - n + e - F`, where `c`, `n` and `e`
count the components, vertices and edges of the graph, and `F` counts the cycles of the face
permutation together with the isolated vertices. For a finite graph and a rotation system it is
twice the total genus of `SimpleGraph.rotationMap`. -/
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

/-- **The genus of a rotation system is the total genus of its map.** -/
theorem twiceRotationGenus_eq_two_mul_totalGenus (h : G.IsRotationSystem σ) :
    G.twiceRotationGenus σ = 2 * ((G.rotationMap σ).totalGenus : ℤ) := by
  rw [(G.rotationMap σ).two_mul_totalGenus,
    CombinatorialMap.eulerChar_eq_vertexCount_sub_edgeCount_add_faceCount,
    h.vertexCount_rotationMap, edgeCount_rotationMap, faceCount_rotationMap,
    twiceRotationGenus_def, Nat.card_coe_set_eq]
  have hc := h.natCard_connectedComponent_rotationMap_add_ncard_isIsolated
  have hv : G.support.ncard + {v | G.IsIsolated v}.ncard = Nat.card V := by
    have hs : {v | G.IsIsolated v} = G.supportᶜ :=
      Set.ext fun v ↦ by simp
    rw [hs, Set.ncard_add_ncard_compl]
  omega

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

/-- The bijection of darts induced by an isomorphism of simple graphs. -/
def dartEquiv : G.Dart ≃ H.Dart where
  toFun := e.toHom.mapDart
  invFun := e.symm.toHom.mapDart
  left_inv _ := Dart.ext _ _ (Prod.ext (e.symm_apply_apply _) (e.symm_apply_apply _))
  right_inv _ := Dart.ext _ _ (Prod.ext (e.apply_symm_apply _) (e.apply_symm_apply _))

@[simp]
theorem dartEquiv_apply_toProd (d : G.Dart) : (e.dartEquiv d).toProd = d.toProd.map e e := (rfl)

@[simp]
theorem dartEquiv_symm : e.dartEquiv.symm = e.symm.dartEquiv := (rfl)

/-- The induced bijection of darts carries reversal to reversal. -/
@[simp]
theorem permCongr_dartReversal : e.dartEquiv.permCongr G.dartReversal = H.dartReversal := by
  refine Equiv.ext fun d ↦ Dart.ext _ _ (Prod.ext ?_ ?_)
  · exact e.apply_symm_apply d.snd
  · exact e.apply_symm_apply d.fst

/-- Transporting a rotation along an isomorphism relabels its map. -/
@[simp]
theorem rotationMap_permCongr (σ : Perm G.Dart) :
    H.rotationMap (e.dartEquiv.permCongr σ) = (G.rotationMap σ).transport e.dartEquiv :=
  CombinatorialMap.ext (by simp) (by simp)

/-- An isomorphism carries rotation systems to rotation systems. -/
theorem isRotationSystem_permCongr {σ : Perm G.Dart} (h : G.IsRotationSystem σ) :
    H.IsRotationSystem (e.dartEquiv.permCongr σ) where
  fst_apply d := by
    have hd := congrArg e (h.fst_apply (e.dartEquiv.symm d))
    exact hd.trans (e.apply_symm_apply d.fst)
  sameCycle d d' hd := by
    rw [Perm.sameCycle_permCongr_iff]
    exact h.sameCycle _ _ (congrArg e.symm hd)

/-- An isomorphism preserves the genus of a rotation. -/
@[simp]
theorem twiceRotationGenus_permCongr (σ : Perm G.Dart) :
    H.twiceRotationGenus (e.dartEquiv.permCongr σ) = G.twiceRotationGenus σ := by
  have hiso : {v | H.IsIsolated v} = e '' {v | G.IsIsolated v} := by
    ext w
    obtain ⟨v, rfl⟩ := e.surjective w
    simp only [e.injective.mem_set_image, Set.mem_ofPred_eq, IsIsolated, e.surjective.forall,
      e.map_adj_iff]
  have hface : e.dartEquiv.permCongr σ * H.dartReversal =
      e.dartEquiv.permCongr (σ * G.dartReversal) := by
    rw [← e.permCongr_dartReversal, ← Equiv.permCongrHom_coe, map_mul]
  rw [twiceRotationGenus_def, twiceRotationGenus_def, hiso, hface, orbitCount_permCongr,
    Set.ncard_image_of_injective _ e.injective, Nat.card_congr e.connectedComponentEquiv,
    Nat.card_congr e.toEquiv, ← Nat.card_coe_set_eq G.edgeSet, ← Nat.card_coe_set_eq H.edgeSet,
    Nat.card_congr e.mapEdgeSet]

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
