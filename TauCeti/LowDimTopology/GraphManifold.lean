/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Serre.Basic
public import TauCeti.Geometry.Manifold.Basic
public import TauCeti.LowDimTopology.SeifertFibration
import TauCeti.Combinatorics.Quiver.Reachable
import TauCeti.Geometry.Manifold.Boundary.Charts
import TauCeti.Topology.Connected.Basic
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.LocallyFinite.Sigma

/-!
# Graph manifolds and their decomposition graphs

Following Waldhausen, *Eine Klasse von 3-dimensionalen Mannigfaltigkeiten I* (1967),
we consider spaces assembled from finitely many Seifert fibred pieces along tori.
A `GraphManifoldDecomposition` records embedded pieces. Thus a self-gluing needs
subdivision, for example by inserting a product piece. The condition on intersections
requires entire boundary components on both sides, excluding contact along a disc.

`GraphManifoldDecomposition.map` transports the inclusions along a homeomorphism
while retaining the same indices and pieces.

The darts of `GraphManifoldDecomposition.graph` record connected components of pairwise
intersections in the ambient space. This keeps parallel edges distinct and makes reversal
independent of choices of parametrizations. Each dart pulls back to a whole boundary
torus on each side, and `GraphManifoldDecomposition.Dart.gluing` identifies the two
copies pointwise over the ambient space. The graph is finite and is connected exactly
when the ambient space is connected.
The homeomorphism `GraphManifoldDecomposition.realizationHomeomorph` recovers the
space as the quotient of the disjoint union by the attaching maps.

The definition makes sense without an ambient manifold hypothesis. In this generality
three pieces could share the same torus, and the graph records each pair separately.
-/

public section

open Set Topology
open scoped Manifold

namespace TauCeti

universe u

/-- A finite cover by embedded compact connected Seifert fibred three-manifolds
meeting along whole boundary tori. -/
structure GraphManifoldDecomposition (M : Type u) [TopologicalSpace M] where
  /-- Index of the pieces. -/
  ι : Type
  [finite : Finite ι]
  /-- The spaces before gluing. -/
  piece : ι → Type u
  [topologicalSpace : ∀ i, TopologicalSpace (piece i)]
  [chartedSpace : ∀ i, ChartedSpace (EuclideanHalfSpace 3) (piece i)]
  /-- The maps into the assembled space. -/
  incl : ∀ i, piece i → M
  isCompactConnectedThreeManifold : ∀ i, IsCompactConnectedThreeManifold (piece i)
  isSeifertFibered : ∀ i, IsSeifertFibered (piece i)
  isClosedEmbedding_incl : ∀ i, IsClosedEmbedding (incl i)
  iUnion_range_incl : ⋃ i, range (incl i) = univ
  /-- At any point of contact the entire boundary component is a shared torus. -/
  mem_boundary_of_mem_range : ∀ i j, i ≠ j → ∀ x : piece i, incl i x ∈ range (incl j) →
    x ∈ (𝓡∂ 3).boundary (piece i) ∧
      connectedComponentIn ((𝓡∂ 3).boundary (piece i)) x ⊆ incl i ⁻¹' range (incl j) ∧
      Nonempty (connectedComponentIn ((𝓡∂ 3).boundary (piece i)) x ≃ₜ Circle × Circle)

attribute [instance] GraphManifoldDecomposition.finite GraphManifoldDecomposition.topologicalSpace
  GraphManifoldDecomposition.chartedSpace

/-- A graph manifold admits a decomposition into Seifert fibred pieces along tori. -/
def IsGraphManifold (M : Type u) [TopologicalSpace M] : Prop :=
  Nonempty (GraphManifoldDecomposition M)

variable {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]

theorem isGraphManifold_iff : IsGraphManifold M ↔ Nonempty (GraphManifoldDecomposition M) :=
  Iff.rfl

section

variable [ChartedSpace (EuclideanHalfSpace 3) M] (h : IsSeifertFibered M)
  (hM : IsCompactConnectedThreeManifold M)

/-- The one-piece decomposition of a compact connected Seifert fibred three-manifold.
The vertex type and the unique piece reduce to `Unit` and `M`, respectively. -/
abbrev IsSeifertFibered.onePiece (h : IsSeifertFibered M)
    (hM : IsCompactConnectedThreeManifold M) : GraphManifoldDecomposition M where
  ι := Unit
  piece := fun _ ↦ M
  incl := fun _ ↦ id
  isCompactConnectedThreeManifold := fun _ ↦ hM
  isSeifertFibered := fun _ ↦ h
  isClosedEmbedding_incl := fun _ ↦ IsClosedEmbedding.id
  iUnion_range_incl := by simp only [range_id, iUnion_const]
  mem_boundary_of_mem_range := fun _ _ hne ↦ (hne (Subsingleton.elim _ _)).elim

@[simp] theorem IsSeifertFibered.onePiece_ι : (h.onePiece hM).ι = Unit := (rfl)

@[simp] theorem IsSeifertFibered.onePiece_piece (i : Unit) : (h.onePiece hM).piece i = M := (rfl)

@[simp] theorem IsSeifertFibered.onePiece_incl (i : Unit) :
    (h.onePiece hM).incl i = id := (rfl)

/-- A compact connected Seifert fibred three-manifold is a graph manifold with one piece. -/
theorem IsSeifertFibered.isGraphManifold (h : IsSeifertFibered M)
    (hM : IsCompactConnectedThreeManifold M) : IsGraphManifold M :=
  ⟨h.onePiece hM⟩

end

namespace GraphManifoldDecomposition

variable (D : GraphManifoldDecomposition M) (e : M ≃ₜ N)

/-- Transport the embedded pieces through a homeomorphism of the ambient space. -/
abbrev map (D : GraphManifoldDecomposition M) (e : M ≃ₜ N) : GraphManifoldDecomposition N where
  ι := D.ι
  piece := D.piece
  incl := fun i ↦ e ∘ D.incl i
  isCompactConnectedThreeManifold := D.isCompactConnectedThreeManifold
  isSeifertFibered := D.isSeifertFibered
  isClosedEmbedding_incl := fun i ↦ e.isClosedEmbedding.comp (D.isClosedEmbedding_incl i)
  iUnion_range_incl := by
    simp only [range_comp, ← image_iUnion, D.iUnion_range_incl, image_univ,
      e.surjective.range_eq]
  mem_boundary_of_mem_range := by
    intro i j hij x
    simp only [range_comp, Function.comp_apply, e.injective.mem_set_image,
      preimage_comp, e.injective.preimage_image]
    exact D.mem_boundary_of_mem_range i j hij x

@[simp] theorem map_ι : (D.map e).ι = D.ι := (rfl)

@[simp] theorem map_piece (i : D.ι) : (D.map e).piece i = D.piece i := (rfl)

@[simp] theorem map_incl (i : D.ι) : (D.map e).incl i = e ∘ D.incl i := (rfl)

end GraphManifoldDecomposition

/-- Transport a graph manifold structure through a homeomorphism. -/
theorem IsGraphManifold.map (h : IsGraphManifold M) (e : M ≃ₜ N) : IsGraphManifold N :=
  h.elim fun D ↦ ⟨D.map e⟩

/-- Being a graph manifold is a topological invariant. -/
theorem _root_.Homeomorph.isGraphManifold_iff (e : M ≃ₜ N) :
    IsGraphManifold M ↔ IsGraphManifold N :=
  ⟨fun h ↦ h.map e, fun h ↦ h.map e.symm⟩

namespace GraphManifoldDecomposition

variable (D : GraphManifoldDecomposition M) {i j : D.ι}

/-- The entire component of an intersection is seen in either piece as exactly
the boundary component through the point of contact. -/
theorem image_boundary_component (hij : i ≠ j) {x : D.piece i}
    (hx : D.incl i x ∈ range (D.incl j)) :
    D.incl i '' connectedComponentIn ((𝓡∂ 3).boundary (D.piece i)) x =
      connectedComponentIn (range (D.incl i) ∩ range (D.incl j)) (D.incl i x) := by
  let F := range (D.incl i) ∩ range (D.incl j)
  have hsub : connectedComponentIn F (D.incl i x) ⊆ range (D.incl i) :=
    (connectedComponentIn_subset _ _).trans inter_subset_left
  rw [← (D.isClosedEmbedding_incl i).isInducing.image_connectedComponentIn_preimage hsub]
  congr 1
  obtain ⟨hb, hc, _⟩ := D.mem_boundary_of_mem_range i j hij x hx
  symm
  refine connectedComponentIn_eq_of_mem_of_subset ?_ (mem_connectedComponentIn hb) ?_
  · exact fun y hy ↦ (D.mem_boundary_of_mem_range i j hij y hy.2).1
  · exact fun y hy ↦ ⟨mem_range_self y, hc hy⟩

/-- An oriented incidence of a shared torus, identified by its two pieces and
its underlying subset of the assembled space. -/
@[ext]
structure Dart where
  /-- Initial piece. -/
  src : D.ι
  /-- Terminal piece. -/
  tgt : D.ι
  /-- The common torus in the assembled space. -/
  carrier : Set M
  ne : src ≠ tgt
  component : ∃ x ∈ range (D.incl src) ∩ range (D.incl tgt),
    connectedComponentIn (range (D.incl src) ∩ range (D.incl tgt)) x = carrier

namespace Dart

variable {D} (d : D.Dart)

/-- Reverse the direction across the same torus. The endpoints and carrier reduce
so that the inverse attaching map has the expected domain and codomain. -/
abbrev rev : D.Dart where
  src := d.tgt
  tgt := d.src
  carrier := d.carrier
  ne := d.ne.symm
  component := by rw [inter_comm]; exact d.component

@[simp] theorem src_rev : d.rev.src = d.tgt := (rfl)
@[simp] theorem tgt_rev : d.rev.tgt = d.src := (rfl)
@[simp] theorem carrier_rev : d.rev.carrier = d.carrier := (rfl)
@[simp] theorem rev_rev : d.rev.rev = d := (rfl)

theorem rev_ne : d.rev ≠ d := fun h ↦ d.ne (congrArg src h.symm)

/-- Each point of the torus belongs to both pieces. -/
theorem subset_inter : d.carrier ⊆ range (D.incl d.src) ∩ range (D.incl d.tgt) := by
  obtain ⟨x, _, h⟩ := d.component
  rw [← h]
  exact connectedComponentIn_subset _ _

theorem nonempty : d.carrier.Nonempty := by
  obtain ⟨x, hx, h⟩ := d.component
  exact ⟨x, h ▸ mem_connectedComponentIn hx⟩

theorem isClosed : IsClosed d.carrier := by
  obtain ⟨x, _, h⟩ := d.component
  rw [← h]
  exact ((D.isClosedEmbedding_incl d.src).isClosed_range.inter
    (D.isClosedEmbedding_incl d.tgt).isClosed_range).connectedComponentIn

/-- The shared torus is the component through any of its points. -/
theorem connectedComponentIn_eq {x : M} (hx : x ∈ d.carrier) :
    connectedComponentIn (range (D.incl d.src) ∩ range (D.incl d.tgt)) x = d.carrier := by
  obtain ⟨y, _, h⟩ := d.component
  rw [← h] at hx ⊢
  exact (_root_.connectedComponentIn_eq hx).symm

/-- The attaching locus in the initial piece. -/
theorem preimage_eq_boundary_component {x : D.piece d.src} (hx : D.incl d.src x ∈ d.carrier) :
    D.incl d.src ⁻¹' d.carrier =
      connectedComponentIn ((𝓡∂ 3).boundary (D.piece d.src)) x := by
  have he := (D.image_boundary_component d.ne (d.subset_inter hx).2).trans
    (d.connectedComponentIn_eq hx)
  rw [← he, (D.isClosedEmbedding_incl d.src).injective.preimage_image]

/-- Every dart meets the initial piece in a torus. -/
theorem nonempty_homeomorph_prod_circle :
    Nonempty ((D.incl d.src ⁻¹' d.carrier) ≃ₜ Circle × Circle) := by
  obtain ⟨y, hy⟩ := d.nonempty
  obtain ⟨x, rfl⟩ := (d.subset_inter hy).1
  rw [d.preimage_eq_boundary_component hy]
  exact (D.mem_boundary_of_mem_range _ _ d.ne x (d.subset_inter hy).2).2.2

/-- The canonical attaching homeomorphism. Its graph consists of pairs of points
that have the same image in the assembled space. -/
noncomputable def gluing :
    (D.incl d.src ⁻¹' d.carrier) ≃ₜ (D.incl d.tgt ⁻¹' d.carrier) :=
  ((D.isClosedEmbedding_incl d.src).isEmbedding.homeomorphOfSubsetRange
    (d.subset_inter.trans inter_subset_left)).trans
    ((D.isClosedEmbedding_incl d.tgt).isEmbedding.homeomorphOfSubsetRange
      (d.subset_inter.trans inter_subset_right)).symm

/-- The attaching homeomorphism identifies points over the same ambient point. -/
@[simp]
theorem incl_gluing (x : D.incl d.src ⁻¹' d.carrier) :
    D.incl d.tgt (d.gluing x) = D.incl d.src x := by
  rw [gluing, Homeomorph.trans_apply]
  -- Read the inverse law in the ambient space using the embedding's coercion law.
  let e := (D.isClosedEmbedding_incl d.tgt).isEmbedding.homeomorphOfSubsetRange
    (d.subset_inter.trans inter_subset_right)
  have he := e.apply_symm_apply
    ((D.isClosedEmbedding_incl d.src).isEmbedding.homeomorphOfSubsetRange
      (d.subset_inter.trans inter_subset_left) x)
  simpa only [e, IsEmbedding.homeomorphOfSubsetRange_apply_coe] using congrArg Subtype.val he

/-- Crossing in the opposite direction uses the inverse gluing. -/
@[simp] theorem gluing_rev : d.rev.gluing = d.gluing.symm := (rfl)

/-- The inverse attaching map also preserves the ambient point. -/
@[simp] theorem incl_gluing_symm (y : D.incl d.tgt ⁻¹' d.carrier) :
    D.incl d.src (d.gluing.symm y) = D.incl d.tgt y :=
  d.rev.incl_gluing y

/-- Distinct tori between the same ordered pair of pieces are disjoint. -/
theorem eq_of_mem {e : D.Dart} (hs : d.src = e.src) (ht : d.tgt = e.tgt)
    {x : M} (hx : x ∈ d.carrier) (hy : x ∈ e.carrier) : d = e := by
  apply Dart.ext hs ht
  rw [← d.connectedComponentIn_eq hx, ← e.connectedComponentIn_eq hy, hs, ht]

end Dart

/-- The torus through a point of contact gives exactly one dart in the given direction. -/
theorem existsUnique_dart_of_mem_inter (hij : i ≠ j) {x : M}
    (hx : x ∈ range (D.incl i) ∩ range (D.incl j)) :
    ∃! d : D.Dart, d.src = i ∧ d.tgt = j ∧ x ∈ d.carrier := by
  let d : D.Dart := ⟨i, j, _, hij, x, hx, rfl⟩
  have hd : x ∈ d.carrier := mem_connectedComponentIn hx
  exact ⟨d, ⟨rfl, rfl, hd⟩, fun e he ↦ e.eq_of_mem he.1 he.2.1 he.2.2 hd⟩

/-- The possible shared tori form a finite family since each piece has compact,
locally connected boundary. -/
theorem finite_range_carrier : (range (Dart.carrier (D := D))).Finite := by
  let B (i : D.ι) := (𝓡∂ 3).boundary (D.piece i)
  have hfin (i : D.ι) : (connectedComponentIn (B i) '' B i).Finite := by
    have := (isCompactConnectedThreeManifold_iff.mp
      (D.isCompactConnectedThreeManifold i)).2.2.1
    have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) (B i)
    exact finite_connectedComponents_iff_finite_image_connectedComponentIn.mp inferInstance
  refine (finite_iUnion fun i ↦ (hfin i).image (Set.image (D.incl i))).subset ?_
  rintro _ ⟨d, rfl⟩
  obtain ⟨y, hy⟩ := d.nonempty
  obtain ⟨x, rfl⟩ := (d.subset_inter hy).1
  have hx := (d.subset_inter hy).2
  exact mem_iUnion.mpr ⟨d.src, _, ⟨x, (D.mem_boundary_of_mem_range _ _ d.ne x hx).1, rfl⟩,
    (D.image_boundary_component d.ne hx).trans (d.connectedComponentIn_eq hy)⟩

instance : Finite D.Dart := by
  have := D.finite_range_carrier.to_subtype
  let f (d : D.Dart) : D.ι × D.ι × range (Dart.carrier (D := D)) :=
    (d.src, d.tgt, ⟨d.carrier, mem_range_self d⟩)
  apply Finite.of_injective f
  intro d e h
  simp only [f, Prod.mk.injEq, Subtype.mk.injEq] at h
  exact Dart.ext h.1 h.2.1 h.2.2

/-- The decomposition graph, with one pair of opposite darts per connected component
of the intersection of each unordered pair of distinct pieces.
Its carriers reduce to the piece indices and the darts of the decomposition. -/
abbrev graph : SerreGraph where
  V := D.ι
  E := D.Dart
  src := Dart.src
  rev := Dart.rev
  rev_rev := Dart.rev_rev
  rev_ne := Dart.rev_ne

@[simp] theorem graph_src (d : D.Dart) : D.graph.src d = d.src := (rfl)
@[simp] theorem graph_tgt (d : D.Dart) : D.graph.tgt d = d.tgt := (rfl)
@[simp] theorem graph_rev (d : D.Dart) : D.graph.rev d = d.rev := (rfl)

/-- Two pieces are joined by a dart precisely when they are distinct and intersect. -/
theorem nonempty_hom_iff (i j : D.ι) :
    Nonempty (D.graph.toQuiver.Hom i j) ↔
      i ≠ j ∧ (range (D.incl i) ∩ range (D.incl j)).Nonempty := by
  constructor
  · rintro ⟨d, rfl, rfl⟩
    exact ⟨d.ne, d.nonempty.mono d.subset_inter⟩
  · rintro ⟨hne, x, hx⟩
    obtain ⟨d, hs, ht, _⟩ := (D.existsUnique_dart_of_mem_inter hne hx).exists
    exact ⟨d, hs, ht⟩

/-- Paths in the decomposition graph correspond to chains of intersecting pieces. -/
theorem nonempty_path_iff (i j : D.ι) :
    Nonempty (D.graph.Path i j) ↔ Relation.ReflTransGen
      (fun a b ↦ a ≠ b ∧ (range (D.incl a) ∩ range (D.incl b)).Nonempty) i j := by
  let : Quiver D.ι := D.graph.toQuiver
  refine (Quiver.reachable_iff_reflTransGen (a := i) (b := j)).trans (Iff.of_eq ?_)
  exact congrArg (Relation.ReflTransGen · i j) (funext₂ fun a b ↦ propext (D.nonempty_hom_iff a b))

/-- Preconnectivity is detected by the decomposition graph, even for an empty cover. -/
theorem graph_preconnected_iff : D.graph.Preconnected ↔ PreconnectedSpace M := by
  rw [SerreGraph.preconnected_iff, preconnectedSpace_iff_univ, ← D.iUnion_range_incl]
  have hc (i : D.ι) : IsConnected (range (D.incl i)) := by
    have := (isCompactConnectedThreeManifold_iff.mp
      (D.isCompactConnectedThreeManifold i)).2.2.2
    exact isConnected_range (D.isClosedEmbedding_incl i).continuous
  rw [isPreconnected_iUnion_iff_reflTransGen (R := fun i j ↦
    (range (D.incl i) ∩ range (D.incl j)).Nonempty) (locallyFinite_of_finite _)
    (fun i ↦ (D.isClosedEmbedding_incl i).isClosed_range)
    (fun i ↦ (hc i).isPreconnected) (fun i ↦ (hc i).nonempty) (fun _ _ _ ↦ Iff.rfl)]
  exact forall_congr' fun i ↦ forall_congr' fun j ↦ D.nonempty_path_iff i j

/-- A decomposition has connected graph exactly when the space is connected. -/
theorem graph_connected_iff : D.graph.Connected ↔ ConnectedSpace M := by
  rw [SerreGraph.connected_iff, D.graph_preconnected_iff]
  constructor
  · rintro ⟨⟨i⟩, h⟩
    have := (isCompactConnectedThreeManifold_iff.mp
      (D.isCompactConnectedThreeManifold i)).2.2.2
    exact { toPreconnectedSpace := h, toNonempty := Nonempty.map (D.incl i) inferInstance }
  · intro h
    exact ⟨nonempty_of_nonempty_iUnion_eq_univ D.iUnion_range_incl, h.toPreconnectedSpace⟩

/-- The projection from the disjoint union of the pieces is a quotient map.
The closed cover gives the final topology without any separation assumption on `M`. -/
theorem isQuotientMap_sigma_incl :
    IsQuotientMap (fun x : Σ i, D.piece i ↦ D.incl x.1 x.2) := by
  exact LocallyFinite.isQuotientMap_sigma (f := D.incl) (locallyFinite_of_finite _)
    (fun i ↦ (D.isClosedEmbedding_incl i).continuous)
    (fun i ↦ (D.isClosedEmbedding_incl i).isClosedMap) D.iUnion_range_incl

/-- A single gluing step on the disjoint union, specified by a dart and a point
of its attaching torus. -/
def Glued (p q : Σ i, D.piece i) : Prop :=
  ∃ (d : D.Dart) (x : D.incl d.src ⁻¹' d.carrier),
    p = ⟨d.src, x.val⟩ ∧ q = ⟨d.tgt, (d.gluing x).val⟩

/-- Unpack a gluing step into an actual dart and a point of its source torus. -/
theorem glued_iff_exists_dart (p q : Σ i, D.piece i) :
    D.Glued p q ↔ ∃ (d : D.Dart) (x : D.incl d.src ⁻¹' d.carrier),
      p = ⟨d.src, x.val⟩ ∧ q = ⟨d.tgt, (d.gluing x).val⟩ :=
  Iff.rfl

/-- Two points in different pieces project to the same point precisely when
one of the attaching maps identifies them. -/
theorem glued_iff (p q : Σ i, D.piece i) :
    D.Glued p q ↔ p.1 ≠ q.1 ∧ D.incl p.1 p.2 = D.incl q.1 q.2 := by
  constructor
  · rintro ⟨d, x, rfl, rfl⟩
    exact ⟨d.ne, (d.incl_gluing x).symm⟩
  · rcases p with ⟨i, x⟩
    rcases q with ⟨j, y⟩
    rintro ⟨hij, hxy⟩
    have hx : D.incl i x ∈ range (D.incl i) ∩ range (D.incl j) :=
      ⟨mem_range_self _, y, hxy.symm⟩
    obtain ⟨d, rfl, rfl, hd⟩ := (D.existsUnique_dart_of_mem_inter (i := i) (j := j) hij hx).exists
    let z : D.incl d.src ⁻¹' d.carrier := ⟨x, hd⟩
    refine ⟨d, z, rfl, congrArg (Sigma.mk d.tgt) ?_⟩
    exact (D.isClosedEmbedding_incl d.tgt).injective (hxy.symm.trans (d.incl_gluing z).symm)

/-- The disjoint union modulo the attaching homeomorphisms recovers the original
space. No choice of coordinates on the tori is needed. -/
noncomputable def realizationHomeomorph : Quot D.Glued ≃ₜ M := by
  let f : Quot D.Glued → M := Quot.lift (fun p ↦ D.incl p.1 p.2)
    fun p q h ↦ ((D.glued_iff p q).mp h).2
  refine IsHomeomorph.homeomorph f (isHomeomorph_iff_isQuotientMap_injective.mpr
    ⟨isQuotientMap_quot_mk.of_comp_isQuotientMap D.isQuotientMap_sigma_incl, ?_⟩)
  intro p q
  refine Quot.induction_on₂ p q fun a b h ↦ ?_
  -- On representatives the quotient lift computes to the piece inclusions.
  by_cases hij : a.1 = b.1
  · obtain ⟨i, x⟩ := a
    obtain ⟨j, y⟩ := b
    dsimp only at hij
    subst j
    have hxy : x = y := (D.isClosedEmbedding_incl i).injective h
    rw [hxy]
  · exact Quot.sound ((D.glued_iff a b).mpr ⟨hij, h⟩)

/-- The reconstruction sends each point to its given inclusion. -/
@[simp]
theorem realizationHomeomorph_mk (p : Σ i, D.piece i) :
    D.realizationHomeomorph (Quot.mk _ p) = D.incl p.1 p.2 := (rfl)

/-- The inverse reconstruction takes an included point to its class in the quotient. -/
@[simp]
theorem realizationHomeomorph_symm_incl (i : D.ι) (x : D.piece i) :
    D.realizationHomeomorph.symm (D.incl i x) = Quot.mk _ ⟨i, x⟩ :=
  D.realizationHomeomorph.symm_apply_eq.mpr (D.realizationHomeomorph_mk ⟨i, x⟩).symm

end GraphManifoldDecomposition

end TauCeti
