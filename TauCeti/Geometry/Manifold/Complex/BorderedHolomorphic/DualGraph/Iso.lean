/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.DualGraph.Iso
public import TauCeti.Geometry.Manifold.Complex.BorderedHolomorphic.DualGraph
import TauCeti.Data.Sym.Sym2

/-!
# Isomorphisms of dual graphs of bordered domains

The dual graph `TauCeti.BorderedDualGraph ι κ` of a nodal domain with boundary is determined by the
domain only up to relabelling its components, its interior and boundary nodes and its collapsed
circles, and the two branches of a node come in no preferred order. An **isomorphism** of such dual
graphs is therefore a family of bijections, between the vertices, the interior nodes, the boundary
nodes and the collapsed circles, which carries the unordered pair of components carrying the two
branches of each node (`TauCeti.BorderedDualGraph.ends`, `TauCeti.BorderedDualGraph.boundaryEnds`)
to that of its image, carries the component of each collapsed circle to the component of its image,
preserves the genus and the number of boundary circles of every component, and preserves the
components carrying every interior and boundary special point. A dual graph lists the components of
the two branches of a node in an order, which an isomorphism need not respect. An isomorphism
records no bijection between the branches: exchanging the two branches of a node that joins a
component to itself induces the identity isomorphism. The labels of the special points, which
record for instance the original and auxiliary marks and the signs of the ends, are preserved
individually. The definition and its basic API extend the closed-curve `TauCeti.DualGraph.Iso` to
boundary nodes, collapsed circles and boundary special points.

These are the automorphism arrows between combinatorial types of bordered domains: isomorphic
domains have isomorphic dual graphs. All the numerical invariants are preserved, the valences, the
numbers of special points and collapsed circles on each component, the log-canonical degrees of the
doubles and the Euler characteristic of a smoothing, hence stability. Isomorphisms are compatible
with the constructions on dual graphs: reindexing or forgetting special points, smoothing a
collapsed circle, and viewing a closed nodal curve as a domain without boundary.

## Main definitions

* `TauCeti.BorderedDualGraph.Iso G H`: the isomorphisms from `G` to `H`, with `Iso.refl`,
  `Iso.symm` and `Iso.trans`.
* `TauCeti.BorderedDualGraph.Iso.reindex`, `TauCeti.BorderedDualGraph.Iso.smoothCollapsedCircle`
  and `TauCeti.BorderedDualGraph.Iso.ofDualGraph`: the isomorphisms induced on reindexed domains, on
  smoothings of corresponding collapsed circles and on closed nodal curves.

## Main results

* `TauCeti.BorderedDualGraph.Iso.doubleLogCanonicalDegree_vertexEquiv`: isomorphisms preserve the
  log-canonical degrees of the doubles of the components.
* `TauCeti.BorderedDualGraph.Iso.eulerChar_eq` and `TauCeti.BorderedDualGraph.Iso.isStable_iff`:
  isomorphic domains have the same Euler characteristic and are simultaneously stable.

## References

* F. Bourgeois, Y. Eliashberg, H. Hofer, K. Wysocki and E. Zehnder, *Compactness results in
  symplectic field theory*, Geom. Topol. **7** (2003), 799–888, arXiv:math/0308183, §4.1 and §4.4
  (stable punctured nodal Riemann surfaces, their decorations at the nodes and their equivalence).
* E. Arbarello, M. Cornalba and P. A. Griffiths, *Geometry of Algebraic Curves, Volume II*,
  Chapter X, §2, for isomorphisms of dual graphs of closed pointed nodal curves.
-/

public section

namespace TauCeti

namespace BorderedDualGraph

open Finset

universe u u' u'' v w

variable {ι : Type v} {κ : Type w}

/-- An **isomorphism** of dual graphs of bordered domains: bijections of the components, of the
interior nodes, of the boundary nodes and of the collapsed circles, carrying the unordered pair of
components of each node to that of its image and the component of each collapsed circle to that of
its image, and preserving the genera, the numbers of boundary circles and the components carrying
the interior and boundary special points. A node may be carried to a node whose branches are listed
in the opposite order. -/
@[ext]
structure Iso (G : BorderedDualGraph.{u} ι κ) (H : BorderedDualGraph.{u'} ι κ) where
  /-- The bijection of components. -/
  vertexEquiv : G.Vertex ≃ H.Vertex
  /-- The bijection of interior nodes. -/
  edgeEquiv : G.Edge ≃ H.Edge
  /-- The bijection of boundary nodes. -/
  boundaryEdgeEquiv : G.BoundaryEdge ≃ H.BoundaryEdge
  /-- The bijection of collapsed circles. -/
  collapsedCircleEquiv : G.CollapsedCircle ≃ H.CollapsedCircle
  /-- An interior node is carried to an interior node joining the images of its components, in
  either order. -/
  ends_edgeEquiv (e : G.Edge) : H.ends (edgeEquiv e) = (G.ends e).map vertexEquiv
  /-- A boundary node is carried to a boundary node joining the images of its components, in either
  order. -/
  boundaryEnds_boundaryEdgeEquiv (e : G.BoundaryEdge) :
    H.boundaryEnds (boundaryEdgeEquiv e) = (G.boundaryEnds e).map vertexEquiv
  /-- A collapsed circle is carried to a collapsed circle on the image of its component. -/
  collapsedEndpoint_collapsedCircleEquiv (c : G.CollapsedCircle) :
    H.collapsedEndpoint (collapsedCircleEquiv c) = vertexEquiv (G.collapsedEndpoint c)
  /-- The genera of the components are preserved. -/
  genus_vertexEquiv (x : G.Vertex) : H.genus (vertexEquiv x) = G.genus x
  /-- The numbers of boundary circles of the components are preserved. -/
  numBoundary_vertexEquiv (x : G.Vertex) : H.numBoundary (vertexEquiv x) = G.numBoundary x
  /-- The components carrying the interior special points correspond. -/
  vertexEquiv_marking (i : ι) : vertexEquiv (G.marking i) = H.marking i
  /-- The components carrying the boundary special points correspond. -/
  vertexEquiv_boundaryMarking (j : κ) : vertexEquiv (G.boundaryMarking j) = H.boundaryMarking j

attribute [simp] Iso.ends_edgeEquiv Iso.boundaryEnds_boundaryEdgeEquiv
  Iso.collapsedEndpoint_collapsedCircleEquiv Iso.genus_vertexEquiv Iso.numBoundary_vertexEquiv
  Iso.vertexEquiv_marking Iso.vertexEquiv_boundaryMarking

namespace Iso

variable {G : BorderedDualGraph.{u} ι κ} {H : BorderedDualGraph.{u'} ι κ}
  {K : BorderedDualGraph.{u''} ι κ}

/-! ### Identity, inverse and composite -/

/-- The identity isomorphism. -/
def refl (G : BorderedDualGraph.{u} ι κ) : G.Iso G where
  vertexEquiv := .refl _
  edgeEquiv := .refl _
  boundaryEdgeEquiv := .refl _
  collapsedCircleEquiv := .refl _
  ends_edgeEquiv _ := by simp
  boundaryEnds_boundaryEdgeEquiv _ := by simp
  collapsedEndpoint_collapsedCircleEquiv _ := rfl
  genus_vertexEquiv _ := rfl
  numBoundary_vertexEquiv _ := rfl
  vertexEquiv_marking _ := rfl
  vertexEquiv_boundaryMarking _ := rfl

@[simp]
theorem refl_vertexEquiv (G : BorderedDualGraph.{u} ι κ) : (refl G).vertexEquiv = .refl _ :=
  (rfl)

@[simp]
theorem refl_edgeEquiv (G : BorderedDualGraph.{u} ι κ) : (refl G).edgeEquiv = .refl _ :=
  (rfl)

@[simp]
theorem refl_boundaryEdgeEquiv (G : BorderedDualGraph.{u} ι κ) :
    (refl G).boundaryEdgeEquiv = .refl _ :=
  (rfl)

@[simp]
theorem refl_collapsedCircleEquiv (G : BorderedDualGraph.{u} ι κ) :
    (refl G).collapsedCircleEquiv = .refl _ :=
  (rfl)

/-- The inverse isomorphism. -/
def symm (f : G.Iso H) : H.Iso G where
  vertexEquiv := f.vertexEquiv.symm
  edgeEquiv := f.edgeEquiv.symm
  boundaryEdgeEquiv := f.boundaryEdgeEquiv.symm
  collapsedCircleEquiv := f.collapsedCircleEquiv.symm
  ends_edgeEquiv e := by
    obtain ⟨e, rfl⟩ := f.edgeEquiv.surjective e
    simp [Sym2.map_map]
  boundaryEnds_boundaryEdgeEquiv e := by
    obtain ⟨e, rfl⟩ := f.boundaryEdgeEquiv.surjective e
    simp [Sym2.map_map]
  collapsedEndpoint_collapsedCircleEquiv c := by
    obtain ⟨c, rfl⟩ := f.collapsedCircleEquiv.surjective c
    simp
  genus_vertexEquiv x := by
    obtain ⟨x, rfl⟩ := f.vertexEquiv.surjective x
    simp
  numBoundary_vertexEquiv x := by
    obtain ⟨x, rfl⟩ := f.vertexEquiv.surjective x
    simp
  vertexEquiv_marking i := by rw [← f.vertexEquiv_marking, Equiv.symm_apply_apply]
  vertexEquiv_boundaryMarking j := by
    rw [← f.vertexEquiv_boundaryMarking, Equiv.symm_apply_apply]

@[simp]
theorem symm_vertexEquiv (f : G.Iso H) : f.symm.vertexEquiv = f.vertexEquiv.symm :=
  (rfl)

@[simp]
theorem symm_edgeEquiv (f : G.Iso H) : f.symm.edgeEquiv = f.edgeEquiv.symm :=
  (rfl)

@[simp]
theorem symm_boundaryEdgeEquiv (f : G.Iso H) :
    f.symm.boundaryEdgeEquiv = f.boundaryEdgeEquiv.symm :=
  (rfl)

@[simp]
theorem symm_collapsedCircleEquiv (f : G.Iso H) :
    f.symm.collapsedCircleEquiv = f.collapsedCircleEquiv.symm :=
  (rfl)

/-- The composite of two isomorphisms. -/
def trans (f : G.Iso H) (g : H.Iso K) : G.Iso K where
  vertexEquiv := f.vertexEquiv.trans g.vertexEquiv
  edgeEquiv := f.edgeEquiv.trans g.edgeEquiv
  boundaryEdgeEquiv := f.boundaryEdgeEquiv.trans g.boundaryEdgeEquiv
  collapsedCircleEquiv := f.collapsedCircleEquiv.trans g.collapsedCircleEquiv
  ends_edgeEquiv e := by simp [Sym2.map_map, Function.comp_def]
  boundaryEnds_boundaryEdgeEquiv e := by simp [Sym2.map_map, Function.comp_def]
  collapsedEndpoint_collapsedCircleEquiv c := by simp
  genus_vertexEquiv x := by simp
  numBoundary_vertexEquiv x := by simp
  vertexEquiv_marking i := by simp
  vertexEquiv_boundaryMarking j := by simp

@[simp]
theorem trans_vertexEquiv (f : G.Iso H) (g : H.Iso K) :
    (f.trans g).vertexEquiv = f.vertexEquiv.trans g.vertexEquiv :=
  (rfl)

@[simp]
theorem trans_edgeEquiv (f : G.Iso H) (g : H.Iso K) :
    (f.trans g).edgeEquiv = f.edgeEquiv.trans g.edgeEquiv :=
  (rfl)

@[simp]
theorem trans_boundaryEdgeEquiv (f : G.Iso H) (g : H.Iso K) :
    (f.trans g).boundaryEdgeEquiv = f.boundaryEdgeEquiv.trans g.boundaryEdgeEquiv :=
  (rfl)

@[simp]
theorem trans_collapsedCircleEquiv (f : G.Iso H) (g : H.Iso K) :
    (f.trans g).collapsedCircleEquiv = f.collapsedCircleEquiv.trans g.collapsedCircleEquiv :=
  (rfl)

/-! ### Invariants -/

variable (f : G.Iso H)

include f

/-- The two branches of the image of an interior node lie on the images of the components of its
two branches, possibly in the opposite order. -/
theorem mk_endpoint_edgeEquiv (e : G.Edge) :
    s(H.endpoint (f.edgeEquiv e) 0, H.endpoint (f.edgeEquiv e) 1) =
      s(f.vertexEquiv (G.endpoint e 0), f.vertexEquiv (G.endpoint e 1)) := by
  simpa only [ends_def, Sym2.map_mk] using f.ends_edgeEquiv e

/-- The two branches of the image of a boundary node lie on the images of the components of its
two branches, possibly in the opposite order. -/
theorem mk_boundaryEndpoint_boundaryEdgeEquiv (e : G.BoundaryEdge) :
    s(H.boundaryEndpoint (f.boundaryEdgeEquiv e) 0, H.boundaryEndpoint (f.boundaryEdgeEquiv e) 1) =
      s(f.vertexEquiv (G.boundaryEndpoint e 0), f.vertexEquiv (G.boundaryEndpoint e 1)) := by
  simpa only [boundaryEnds_def, Sym2.map_mk] using f.boundaryEnds_boundaryEdgeEquiv e

/-- A component carries a branch of an interior node exactly when its image carries a branch of
the image of the node. -/
theorem mem_ends_edgeEquiv {x : G.Vertex} {e : G.Edge} :
    f.vertexEquiv x ∈ H.ends (f.edgeEquiv e) ↔ x ∈ G.ends e := by
  rw [ends_edgeEquiv, Sym2.mem_map]
  simp

/-- A component carries a branch of a boundary node exactly when its image carries a branch of the
image of the node. -/
theorem mem_boundaryEnds_boundaryEdgeEquiv {x : G.Vertex} {e : G.BoundaryEdge} :
    f.vertexEquiv x ∈ H.boundaryEnds (f.boundaryEdgeEquiv e) ↔ x ∈ G.boundaryEnds e := by
  rw [boundaryEnds_boundaryEdgeEquiv, Sym2.mem_map]
  simp

/-- Isomorphisms preserve the interior valences. -/
@[simp]
theorem valence_vertexEquiv (x : G.Vertex) : H.valence (f.vertexEquiv x) = G.valence x := by
  rw [valence_eq_sum, valence_eq_sum, ← f.edgeEquiv.sum_comp]
  exact sum_congr rfl fun e _ ↦
    Sym2.card_filter_eq_of_mk_eq f.vertexEquiv.injective (f.mk_endpoint_edgeEquiv e) x

/-- Isomorphisms preserve the boundary valences. -/
@[simp]
theorem boundaryValence_vertexEquiv (x : G.Vertex) :
    H.boundaryValence (f.vertexEquiv x) = G.boundaryValence x := by
  rw [boundaryValence_eq_sum, boundaryValence_eq_sum, ← f.boundaryEdgeEquiv.sum_comp]
  exact sum_congr rfl fun e _ ↦
    Sym2.card_filter_eq_of_mk_eq f.vertexEquiv.injective
      (f.mk_boundaryEndpoint_boundaryEdgeEquiv e) x

/-- Isomorphisms preserve the numbers of collapsed circles on the components. -/
@[simp]
theorem collapsedValence_vertexEquiv (x : G.Vertex) :
    H.collapsedValence (f.vertexEquiv x) = G.collapsedValence x := by
  simp only [collapsedValence_def, card_filter]
  rw [← f.collapsedCircleEquiv.sum_comp]
  simp

/-- Isomorphisms preserve the numbers of interior special points on the components. -/
@[simp]
theorem numMarkings_vertexEquiv [Fintype ι] (x : G.Vertex) :
    H.numMarkings (f.vertexEquiv x) = G.numMarkings x := by
  simp only [numMarkings_def, ← f.vertexEquiv_marking, f.vertexEquiv.injective.eq_iff]

/-- Isomorphisms preserve the numbers of boundary special points on the components. -/
@[simp]
theorem numBoundaryMarkings_vertexEquiv [Fintype κ] (x : G.Vertex) :
    H.numBoundaryMarkings (f.vertexEquiv x) = G.numBoundaryMarkings x := by
  simp only [numBoundaryMarkings_def, ← f.vertexEquiv_boundaryMarking,
    f.vertexEquiv.injective.eq_iff]

/-- Isomorphisms preserve the log-canonical degrees of the doubles of the components. -/
@[simp]
theorem doubleLogCanonicalDegree_vertexEquiv [Fintype ι] [Fintype κ] (x : G.Vertex) :
    H.doubleLogCanonicalDegree (f.vertexEquiv x) = G.doubleLogCanonicalDegree x := by
  simp [doubleLogCanonicalDegree_def]

/-- Isomorphic domains have the same number of components. -/
theorem card_vertex_eq : Fintype.card G.Vertex = Fintype.card H.Vertex :=
  Fintype.card_congr f.vertexEquiv

/-- Isomorphic domains have the same number of interior nodes. -/
theorem card_edge_eq : Fintype.card G.Edge = Fintype.card H.Edge :=
  Fintype.card_congr f.edgeEquiv

/-- Isomorphic domains have the same number of boundary nodes. -/
theorem card_boundaryEdge_eq : Fintype.card G.BoundaryEdge = Fintype.card H.BoundaryEdge :=
  Fintype.card_congr f.boundaryEdgeEquiv

/-- Isomorphic domains have the same number of collapsed circles. -/
theorem card_collapsedCircle_eq :
    Fintype.card G.CollapsedCircle = Fintype.card H.CollapsedCircle :=
  Fintype.card_congr f.collapsedCircleEquiv

/-- Isomorphic domains have smoothings of the same Euler characteristic. -/
theorem eulerChar_eq : G.eulerChar = H.eulerChar := by
  rw [eulerChar_def, eulerChar_def, f.card_edge_eq, f.card_boundaryEdge_eq,
    f.card_collapsedCircle_eq, ← f.vertexEquiv.sum_comp]
  simp

/-- Isomorphic domains are simultaneously stable. -/
theorem isStable_iff [Fintype ι] [Fintype κ] : G.IsStable ↔ H.IsStable := by
  simp only [BorderedDualGraph.isStable_iff, ← f.vertexEquiv.forall_congr_right,
    doubleLogCanonicalDegree_vertexEquiv]

omit f

/-! ### Compatibility with the constructions on dual graphs -/

section Reindex

variable {ι' : Type*} {κ' : Type*} (e : ι' → ι) (e' : κ' → κ)

/-- An isomorphism induces an isomorphism of the domains with reindexed special points. Along
`some : ι → Option ι` this is the isomorphism of the domains with the special point `none`
forgotten. -/
def reindex (f : G.Iso H) : (G.reindex e e').Iso (H.reindex e e') where
  vertexEquiv := f.vertexEquiv
  edgeEquiv := f.edgeEquiv
  boundaryEdgeEquiv := f.boundaryEdgeEquiv
  collapsedCircleEquiv := f.collapsedCircleEquiv
  ends_edgeEquiv x := by simp
  boundaryEnds_boundaryEdgeEquiv x := by simp
  collapsedEndpoint_collapsedCircleEquiv c := by simp
  genus_vertexEquiv x := by simp
  numBoundary_vertexEquiv x := by simp
  vertexEquiv_marking i := by simp
  vertexEquiv_boundaryMarking j := by simp

@[simp]
theorem reindex_vertexEquiv (f : G.Iso H) : (f.reindex e e').vertexEquiv = f.vertexEquiv :=
  (rfl)

@[simp]
theorem reindex_edgeEquiv (f : G.Iso H) : (f.reindex e e').edgeEquiv = f.edgeEquiv :=
  (rfl)

@[simp]
theorem reindex_boundaryEdgeEquiv (f : G.Iso H) :
    (f.reindex e e').boundaryEdgeEquiv = f.boundaryEdgeEquiv :=
  (rfl)

@[simp]
theorem reindex_collapsedCircleEquiv (f : G.Iso H) :
    (f.reindex e e').collapsedCircleEquiv = f.collapsedCircleEquiv :=
  (rfl)

end Reindex

section SmoothCollapsedCircle

variable [DecidableEq G.CollapsedCircle] [DecidableEq H.CollapsedCircle] (f : G.Iso H)
  (c : G.CollapsedCircle)

/-- An isomorphism induces an isomorphism of the domains obtained by smoothing a collapsed circle
and its image. -/
def smoothCollapsedCircle :
    (G.smoothCollapsedCircle c).Iso (H.smoothCollapsedCircle (f.collapsedCircleEquiv c)) where
  vertexEquiv := f.vertexEquiv
  edgeEquiv := f.edgeEquiv
  boundaryEdgeEquiv := f.boundaryEdgeEquiv
  collapsedCircleEquiv :=
    f.collapsedCircleEquiv.subtypeEquiv fun _ ↦ f.collapsedCircleEquiv.injective.ne_iff.symm
  ends_edgeEquiv x := by simp
  boundaryEnds_boundaryEdgeEquiv x := by simp
  collapsedEndpoint_collapsedCircleEquiv c' := by simp
  genus_vertexEquiv x := by simp
  numBoundary_vertexEquiv x := by simp
  vertexEquiv_marking i := by simp
  vertexEquiv_boundaryMarking j := by simp

@[simp]
theorem smoothCollapsedCircle_vertexEquiv :
    (f.smoothCollapsedCircle c).vertexEquiv = f.vertexEquiv :=
  (rfl)

@[simp]
theorem smoothCollapsedCircle_edgeEquiv : (f.smoothCollapsedCircle c).edgeEquiv = f.edgeEquiv :=
  (rfl)

@[simp]
theorem smoothCollapsedCircle_boundaryEdgeEquiv :
    (f.smoothCollapsedCircle c).boundaryEdgeEquiv = f.boundaryEdgeEquiv :=
  (rfl)

/-- The isomorphism of smoothings acts on the remaining collapsed circles as the original
isomorphism. -/
@[simp]
theorem coe_smoothCollapsedCircle_collapsedCircleEquiv_apply
    (c' : (G.smoothCollapsedCircle c).CollapsedCircle) :
    ((f.smoothCollapsedCircle c).collapsedCircleEquiv c' : H.CollapsedCircle) =
      f.collapsedCircleEquiv c' :=
  (rfl)

end SmoothCollapsedCircle

section OfDualGraph

variable {G : DualGraph.{u} ι} {H : DualGraph.{u'} ι}

/-- An isomorphism of dual graphs of closed nodal curves is an isomorphism of the domains without
boundary that they define. -/
def ofDualGraph (f : G.Iso H) :
    (BorderedDualGraph.ofDualGraph.{u, v, w} G).Iso (BorderedDualGraph.ofDualGraph.{u', v, w} H)
    where
  vertexEquiv := f.vertexEquiv
  edgeEquiv := f.edgeEquiv
  boundaryEdgeEquiv := Equiv.equivOfIsEmpty _ _
  collapsedCircleEquiv := Equiv.equivOfIsEmpty _ _
  ends_edgeEquiv x := by simp
  boundaryEnds_boundaryEdgeEquiv x := x.elim
  collapsedEndpoint_collapsedCircleEquiv c := c.elim
  genus_vertexEquiv x := by simp
  numBoundary_vertexEquiv _ := by simp
  vertexEquiv_marking i := by simp
  vertexEquiv_boundaryMarking j := j.elim

@[simp]
theorem ofDualGraph_vertexEquiv (f : G.Iso H) :
    (ofDualGraph f : (BorderedDualGraph.ofDualGraph.{u, v, w} G).Iso _).vertexEquiv =
      f.vertexEquiv :=
  (rfl)

@[simp]
theorem ofDualGraph_edgeEquiv (f : G.Iso H) :
    (ofDualGraph f : (BorderedDualGraph.ofDualGraph.{u, v, w} G).Iso _).edgeEquiv = f.edgeEquiv :=
  (rfl)

end OfDualGraph

end Iso

end BorderedDualGraph

end TauCeti
