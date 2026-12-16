/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.DualGraph.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dual graphs of nodal domains with boundary and punctures

The domains of holomorphic curves with Lagrangian boundary conditions and cylindrical or
strip-like ends are nodal Riemann surfaces with boundary, carrying interior and boundary special
points. This file records the combinatorial type of such a domain,
`TauCeti.BorderedDualGraph ι κ`, and the stability condition read off from it.

* The **vertices** are the components of the normalization. Each is a compact Riemann surface of
  genus `g(v)` with `h(v)` boundary circles; it is closed when `h(v) = 0`.
* Nodes come in three kinds. An **interior node** (`Edge`) joins two interior points, as for
  closed nodal curves (`TauCeti.DualGraph`); a **boundary node** (`BoundaryEdge`) joins two
  boundary points. Each of these keeps its two branches, so a node joining a component to itself
  contributes two branches there. At a **collapsed circle** (`CollapsedCircle`) a whole boundary
  circle has shrunk to a point, as when an annulus degenerates to a disc with an interior point,
  or the boundary of a disc to a point of a sphere. In the double it is an isolated real node,
  whose two branches are exchanged by the antiholomorphic involution, so in the normalization of
  the bordered domain it leaves a single interior point on one component
  (`TauCeti.BorderedDualGraph.collapsedEndpoint`).
* The **interior special points** are indexed by `ι` and the **boundary special points** by `κ`.
  Marked points and punctures play the same role here: an interior puncture (a cylindrical end) is
  an interior special point and a boundary puncture (a strip-like end) a boundary special point.
  Labels such as the sign of an end, or the distinction between original and auxiliary marks, are
  carried by the index types, for instance `ι = Marks ⊕ PositiveEnds ⊕ NegativeEnds`.
* Boundary node branches and boundary special points lie on components with nonempty boundary.

The domain need not be connected, since the sources of the curves of cylindrical Heegaard Floer
theory may be disconnected.

**Stability.** The Schottky double of a component `v` is a closed surface of genus
`2 g(v) + h(v) - 1`, on which every interior special point, interior node branch or collapsed
circle appears twice and every boundary one once. The log-canonical degree of the double, which
for a closed surface of genus `g` with `n` special points is `2 g - 2 + n`, is therefore

`2 (2 g(v) - 2 + h(v) + n(v) + val(v) + c(v)) + n_∂(v) + val_∂(v)`

(`TauCeti.BorderedDualGraph.doubleLogCanonicalDegree`), where `n(v)`, `val(v)` and `c(v)` count the
interior special points, interior node branches and collapsed circles on `v` and `n_∂(v)`,
`val_∂(v)` the boundary special points and boundary node branches. It is minus twice the Euler
characteristic of the component with its special points, node branches and collapsed circles
removed, a boundary point counting one half. A component is stable when this number is positive,
the classical criterion for its automorphism group fixing the special points to be finite. For a
closed component the number is twice the closed log-canonical degree
(`TauCeti.BorderedDualGraph.doubleLogCanonicalDegree_ofDualGraph`). For example
(`TauCeti.BorderedDualGraph.isStable_smooth_zero_zero_iff`,
`TauCeti.BorderedDualGraph.isStable_smooth_zero_one_iff`):

* a sphere is stable exactly with at least three special points, which leaves no room for the
  automorphisms `z ↦ a z` fixing `0` and `∞`;
* a disc is stable exactly when `2 n + n_∂ ≥ 3`: with three boundary points, or one interior and
  one boundary point, but not with two boundary punctures (the strip, translated along itself)
  or with one interior point (the disc, rotated about it).

**Additivity.** Smoothing an interior node lowers the Euler characteristic by two, and smoothing a
boundary node or a collapsed circle lowers it by one (a collapsed circle opens up into a boundary
circle, removing a disc), so the Euler characteristic of a smoothing of the domain is

`χ = ∑ᵥ (2 - 2 g(v) - h(v)) - 2 #interior nodes - #boundary nodes - #collapsed circles`

(`TauCeti.BorderedDualGraph.eulerChar`). Each node contributes its two branches to the degrees of
the components it joins, and each collapsed circle two to the degree of its component, so the
degrees add up to `-2 χ + 2 #ι + #κ` (`TauCeti.BorderedDualGraph.sum_doubleLogCanonicalDegree`), a
number determined by the smoothing and its special points alone.

**Smoothing a collapsed circle.** Opening a collapsed circle `c` back into a boundary circle of its
component (`TauCeti.BorderedDualGraph.smoothCollapsedCircle`) changes neither the Euler
characteristic nor the degree of any component
(`TauCeti.BorderedDualGraph.eulerChar_smoothCollapsedCircle`,
`TauCeti.BorderedDualGraph.doubleLogCanonicalDegree_smoothCollapsedCircle`), so it preserves
stability. For example, an annulus with one boundary special point is stable, and so is the disc
with a collapsed circle and that boundary point into which it degenerates, whereas the disc with
the boundary point alone is not.

**Finiteness of stable types.** At a component of positive degree the special points, node
branches and collapsed circles are controlled by the degree:
`2 (n(v) + val(v) + c(v)) + n_∂(v) + val_∂(v)` is at most three times the degree
(`TauCeti.BorderedDualGraph.two_mul_add_le_three_mul_doubleLogCanonicalDegree_of_pos`). Summing
over a stable domain bounds the numbers of components, of nodes and of collapsed circles, and the
genus and number of boundary circles of every component, in terms of `χ`, `#ι` and `#κ` alone. For
a closed domain of arithmetic genus `g` the node bound is the classical `3 g - 3 + n`.

**Forgetting marks.** Forgetting an interior special point lowers the degree of the component
carrying it by two, and forgetting a boundary special point lowers it by one
(`TauCeti.BorderedDualGraph.doubleLogCanonicalDegree_reindex_some_id`,
`TauCeti.BorderedDualGraph.doubleLogCanonicalDegree_reindex_id_some`).

## Main definitions

* `TauCeti.BorderedDualGraph`: the dual graph of a nodal domain with boundary and special points.
* `TauCeti.BorderedDualGraph.doubleLogCanonicalDegree`: the log-canonical degree of the double of
  a component.
* `TauCeti.BorderedDualGraph.eulerChar`: the Euler characteristic of a smoothing.
* `TauCeti.BorderedDualGraph.IsStable`: every component has positive degree.
* `TauCeti.BorderedDualGraph.ofDualGraph`: a closed nodal curve as a domain without boundary.
* `TauCeti.BorderedDualGraph.smooth`: a smooth connected domain.
* `TauCeti.BorderedDualGraph.smoothCollapsedCircle`: the domain with one collapsed circle opened
  up into a boundary circle.

## Main results

* `TauCeti.BorderedDualGraph.sum_doubleLogCanonicalDegree`: the degrees add up to
  `-2 χ + 2 #ι + #κ`.
* `TauCeti.BorderedDualGraph.IsStable.card_vertex_le`,
  `BorderedDualGraph.IsStable.two_mul_card_edge_add_card_boundaryEdge_add_card_collapsedCircle_le`,
  `TauCeti.BorderedDualGraph.IsStable.four_mul_genus_add_two_mul_numBoundary_add_card_vertex_le`:
  the bounds on stable types.
* `TauCeti.BorderedDualGraph.isStable_ofDualGraph_iff`: stability of a closed domain is stability
  of its dual graph.
* `TauCeti.BorderedDualGraph.isStable_smooth_iff`: stability of a smooth connected domain.
* `TauCeti.BorderedDualGraph.eulerChar_smoothCollapsedCircle`,
  `TauCeti.BorderedDualGraph.doubleLogCanonicalDegree_smoothCollapsedCircle` and
  `TauCeti.BorderedDualGraph.isStable_smoothCollapsedCircle_iff`: smoothing a collapsed circle
  preserves the Euler characteristic, the degrees and stability.

## References

* F. Bourgeois, Y. Eliashberg, H. Hofer, K. Wysocki and E. Zehnder, *Compactness results in
  symplectic field theory*, Geom. Topol. **7** (2003), 799–888, arXiv:math/0308183, §4.1 and §4.4
  (stable punctured nodal Riemann surfaces and their decorations at the nodes).
* C.-C. M. Liu, *Moduli of J-holomorphic curves with Lagrangian boundary conditions and open
  Gromov–Witten invariants for an S¹-equivariant pair*, arXiv:math/0210257 (prestable and stable
  bordered Riemann surfaces, read through their complex doubles, and the boundary nodes at which a
  boundary circle collapses).
-/

public section

namespace TauCeti

open Finset

universe u v w

/-- The dual graph of a nodal Riemann surface with boundary, with interior special points indexed
by `ι` and boundary special points indexed by `κ`.

`Vertex` is the finite set of components of the normalization, `genus v` and `numBoundary v` are
the genus and the number of boundary circles of the component `v`. `Edge` is the finite set of
interior nodes and `BoundaryEdge` the finite set of boundary nodes; `endpoint e 0`, `endpoint e 1`
and `boundaryEndpoint e 0`, `boundaryEndpoint e 1` are the components carrying the two branches of
a node. `CollapsedCircle` is the finite set of collapsed boundary circles, and
`collapsedEndpoint c` the component carrying the point to which `c` has collapsed. `marking i` and
`boundaryMarking j` are the components carrying the special points.
Boundary node branches and boundary special points lie on components with nonempty boundary. -/
structure BorderedDualGraph (ι : Type v) (κ : Type w) where
  /-- The finite type of vertices: the components of the normalization. -/
  Vertex : Type u
  /-- The vertices form a finite type. -/
  [vertexFintype : Fintype Vertex]
  /-- Equality of vertices is decidable. -/
  [vertexDecidableEq : DecidableEq Vertex]
  /-- The finite type of edges: the interior nodes. -/
  Edge : Type u
  /-- The edges form a finite type. -/
  [edgeFintype : Fintype Edge]
  /-- The finite type of boundary edges: the boundary nodes. -/
  BoundaryEdge : Type u
  /-- The boundary edges form a finite type. -/
  [boundaryEdgeFintype : Fintype BoundaryEdge]
  /-- The finite type of collapsed circles: the boundary nodes at which a whole boundary circle has
  collapsed to a point. -/
  CollapsedCircle : Type u
  /-- The collapsed circles form a finite type. -/
  [collapsedCircleFintype : Fintype CollapsedCircle]
  /-- The components carrying the two branches of an interior node. -/
  endpoint : Edge → Fin 2 → Vertex
  /-- The components carrying the two branches of a boundary node. -/
  boundaryEndpoint : BoundaryEdge → Fin 2 → Vertex
  /-- The component carrying the interior point to which a boundary circle has collapsed. -/
  collapsedEndpoint : CollapsedCircle → Vertex
  /-- The genus of a normalized component. -/
  genus : Vertex → ℕ
  /-- The number of boundary circles of a normalized component. -/
  numBoundary : Vertex → ℕ
  /-- The component carrying an interior special point. -/
  marking : ι → Vertex
  /-- The component carrying a boundary special point. -/
  boundaryMarking : κ → Vertex
  /-- The branches of a boundary node lie on components with boundary. -/
  numBoundary_boundaryEndpoint_pos : ∀ e i, 0 < numBoundary (boundaryEndpoint e i)
  /-- The boundary special points lie on components with boundary. -/
  numBoundary_boundaryMarking_pos : ∀ j, 0 < numBoundary (boundaryMarking j)

namespace BorderedDualGraph

variable {ι : Type v} {κ : Type w} (G : BorderedDualGraph.{u} ι κ)

instance : Fintype G.Vertex := G.vertexFintype
instance : DecidableEq G.Vertex := G.vertexDecidableEq
instance : Fintype G.Edge := G.edgeFintype
instance : Fintype G.BoundaryEdge := G.boundaryEdgeFintype
instance : Fintype G.CollapsedCircle := G.collapsedCircleFintype

/-! ### Valences and special points -/

/-- The interior valence of a vertex: the number of branches of interior nodes on the component.
An interior node joining the component to itself counts twice. -/
def valence (v : G.Vertex) : ℕ :=
  #{h : G.Edge × Fin 2 | G.endpoint h.1 h.2 = v}

lemma valence_def (v : G.Vertex) :
    G.valence v = #{h : G.Edge × Fin 2 | G.endpoint h.1 h.2 = v} :=
  (rfl)

/-- The boundary valence of a vertex: the number of branches of boundary nodes on the component.
A boundary node joining the component to itself counts twice. -/
def boundaryValence (v : G.Vertex) : ℕ :=
  #{h : G.BoundaryEdge × Fin 2 | G.boundaryEndpoint h.1 h.2 = v}

lemma boundaryValence_def (v : G.Vertex) :
    G.boundaryValence v = #{h : G.BoundaryEdge × Fin 2 | G.boundaryEndpoint h.1 h.2 = v} :=
  (rfl)

/-- The number of collapsed circles on a vertex: the interior points of the component to which a
boundary circle has collapsed. -/
def collapsedValence (v : G.Vertex) : ℕ :=
  #{c : G.CollapsedCircle | G.collapsedEndpoint c = v}

lemma collapsedValence_def (v : G.Vertex) :
    G.collapsedValence v = #{c : G.CollapsedCircle | G.collapsedEndpoint c = v} :=
  (rfl)

/-- The number of interior special points carried by a vertex. -/
def numMarkings [Fintype ι] (v : G.Vertex) : ℕ :=
  #{i : ι | G.marking i = v}

lemma numMarkings_def [Fintype ι] (v : G.Vertex) :
    G.numMarkings v = #{i : ι | G.marking i = v} :=
  (rfl)

/-- The number of boundary special points carried by a vertex. -/
def numBoundaryMarkings [Fintype κ] (v : G.Vertex) : ℕ :=
  #{j : κ | G.boundaryMarking j = v}

lemma numBoundaryMarkings_def [Fintype κ] (v : G.Vertex) :
    G.numBoundaryMarkings v = #{j : κ | G.boundaryMarking j = v} :=
  (rfl)

/-- The unordered pair of components carrying the two branches of an interior node, without
distinguishing the branches. -/
def ends (e : G.Edge) : Sym2 G.Vertex :=
  s(G.endpoint e 0, G.endpoint e 1)

lemma ends_def (e : G.Edge) : G.ends e = s(G.endpoint e 0, G.endpoint e 1) :=
  (rfl)

/-- The unordered pair of components carrying the two branches of a boundary node, without
distinguishing the branches. -/
def boundaryEnds (e : G.BoundaryEdge) : Sym2 G.Vertex :=
  s(G.boundaryEndpoint e 0, G.boundaryEndpoint e 1)

lemma boundaryEnds_def (e : G.BoundaryEdge) :
    G.boundaryEnds e = s(G.boundaryEndpoint e 0, G.boundaryEndpoint e 1) :=
  (rfl)

variable {G} in
/-- A component lies on an interior node exactly when it carries one of its branches. -/
@[simp]
lemma mem_ends_iff {v : G.Vertex} {e : G.Edge} : v ∈ G.ends e ↔ ∃ i, G.endpoint e i = v := by
  simp [ends, Sym2.mem_iff, Fin.exists_fin_two, eq_comm]

variable {G} in
/-- A component lies on a boundary node exactly when it carries one of its branches. -/
@[simp]
lemma mem_boundaryEnds_iff {v : G.Vertex} {e : G.BoundaryEdge} :
    v ∈ G.boundaryEnds e ↔ ∃ i, G.boundaryEndpoint e i = v := by
  simp [boundaryEnds, Sym2.mem_iff, Fin.exists_fin_two, eq_comm]

/-- The interior valence of a vertex is the sum over the interior nodes of the number of their
branches on it. -/
lemma valence_eq_sum (v : G.Vertex) :
    G.valence v = ∑ e, #{i : Fin 2 | G.endpoint e i = v} := by
  simp only [valence_def, card_filter, Fintype.sum_prod_type]

/-- The boundary valence of a vertex is the sum over the boundary nodes of the number of their
branches on it. -/
lemma boundaryValence_eq_sum (v : G.Vertex) :
    G.boundaryValence v = ∑ e, #{i : Fin 2 | G.boundaryEndpoint e i = v} := by
  simp only [boundaryValence_def, card_filter, Fintype.sum_prod_type]

/-- The handshake identity for interior nodes: the interior valences add up to twice the number of
interior nodes. -/
theorem sum_valence : ∑ v, G.valence v = 2 * Fintype.card G.Edge := by
  simpa [valence_def, mul_comm] using
    sum_card_fiberwise_eq_card_filter univ univ fun h : G.Edge × Fin 2 ↦ G.endpoint h.1 h.2

/-- The handshake identity for boundary nodes: the boundary valences add up to twice the number of
boundary nodes. -/
theorem sum_boundaryValence : ∑ v, G.boundaryValence v = 2 * Fintype.card G.BoundaryEdge := by
  simpa [boundaryValence_def, mul_comm] using sum_card_fiberwise_eq_card_filter univ univ
    fun h : G.BoundaryEdge × Fin 2 ↦ G.boundaryEndpoint h.1 h.2

/-- Every collapsed circle lies on exactly one component. -/
theorem sum_collapsedValence : ∑ v, G.collapsedValence v = Fintype.card G.CollapsedCircle := by
  simpa [collapsedValence_def] using
    sum_card_fiberwise_eq_card_filter univ univ G.collapsedEndpoint

/-- Every interior special point lies on exactly one component. -/
theorem sum_numMarkings [Fintype ι] : ∑ v, G.numMarkings v = Fintype.card ι := by
  simpa [numMarkings_def] using sum_card_fiberwise_eq_card_filter univ univ G.marking

/-- Every boundary special point lies on exactly one component. -/
theorem sum_numBoundaryMarkings [Fintype κ] : ∑ v, G.numBoundaryMarkings v = Fintype.card κ := by
  simpa [numBoundaryMarkings_def] using
    sum_card_fiberwise_eq_card_filter univ univ G.boundaryMarking

variable {G}

/-- A closed component carries no branches of boundary nodes. -/
lemma boundaryValence_eq_zero_of_numBoundary_eq_zero {v : G.Vertex} (hv : G.numBoundary v = 0) :
    G.boundaryValence v = 0 := by
  rw [boundaryValence_def, card_eq_zero, filter_eq_empty_iff]
  rintro ⟨e, i⟩ - rfl
  exact (G.numBoundary_boundaryEndpoint_pos e i).ne' hv

/-- A closed component carries no boundary special points. -/
lemma numBoundaryMarkings_eq_zero_of_numBoundary_eq_zero [Fintype κ] {v : G.Vertex}
    (hv : G.numBoundary v = 0) : G.numBoundaryMarkings v = 0 := by
  rw [numBoundaryMarkings_def, card_eq_zero, filter_eq_empty_iff]
  rintro j - rfl
  exact (G.numBoundary_boundaryMarking_pos j).ne' hv

variable (G)

/-! ### Euler characteristic and log-canonical degree -/

/-- The Euler characteristic of a smoothing of the domain: the components contribute
`2 - 2 g(v) - h(v)`, smoothing an interior node lowers it by two, and smoothing a boundary node or
a collapsed circle lowers it by one. -/
def eulerChar : ℤ :=
  ∑ v, (2 - 2 * (G.genus v : ℤ) - G.numBoundary v) - 2 * Fintype.card G.Edge -
    Fintype.card G.BoundaryEdge - Fintype.card G.CollapsedCircle

lemma eulerChar_def : G.eulerChar = ∑ v, (2 - 2 * (G.genus v : ℤ) - G.numBoundary v) -
    2 * Fintype.card G.Edge - Fintype.card G.BoundaryEdge - Fintype.card G.CollapsedCircle :=
  (rfl)

/-- The log-canonical degree of the Schottky double of a component,
`2 (2 g(v) - 2 + h(v) + n(v) + val(v) + c(v)) + n_∂(v) + val_∂(v)`. For a component with boundary
the double is connected of genus `2 g(v) + h(v) - 1`, and carries each interior special point,
interior node branch and collapsed circle twice (a collapsed circle as the two branches of an
isolated real node) and each boundary special point and boundary node branch once; for a closed
component the double is two copies of it, and the degree is twice its log-canonical degree. In
both cases it is minus twice the Euler characteristic of the component with its special points,
node branches and collapsed circles removed, boundary points counting one half. -/
def doubleLogCanonicalDegree [Fintype ι] [Fintype κ] (v : G.Vertex) : ℤ :=
  2 * (2 * G.genus v - 2 + G.numBoundary v + G.valence v + G.collapsedValence v +
    G.numMarkings v) + G.boundaryValence v + G.numBoundaryMarkings v

lemma doubleLogCanonicalDegree_def [Fintype ι] [Fintype κ] (v : G.Vertex) :
    G.doubleLogCanonicalDegree v =
      2 * (2 * G.genus v - 2 + G.numBoundary v + G.valence v + G.collapsedValence v +
        G.numMarkings v) + G.boundaryValence v + G.numBoundaryMarkings v :=
  (rfl)

/-- **Additivity of the degrees.** The log-canonical degrees of the doubles of the components add
up to `-2 χ + 2 #ι + #κ`, where `χ` is the Euler characteristic of a smoothing: each node
contributes its two branches to the components it joins, and each collapsed circle two to its
component. -/
theorem sum_doubleLogCanonicalDegree [Fintype ι] [Fintype κ] :
    ∑ v, G.doubleLogCanonicalDegree v =
      -2 * G.eulerChar + 2 * Fintype.card ι + Fintype.card κ := by
  simp only [doubleLogCanonicalDegree_def, eulerChar_def, sum_add_distrib, ← mul_sum,
    sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← Nat.cast_sum, sum_valence,
    sum_boundaryValence, sum_collapsedValence, sum_numMarkings, sum_numBoundaryMarkings]
  push_cast
  ring

/-! ### Stability -/

/-- A domain is **stable** when every component has positive log-canonical degree of its double,
that is, when every component has finitely many automorphisms fixing its special points and node
branches. -/
def IsStable [Fintype ι] [Fintype κ] : Prop :=
  ∀ v, 0 < G.doubleLogCanonicalDegree v

lemma isStable_iff [Fintype ι] [Fintype κ] :
    G.IsStable ↔ ∀ v, 0 < G.doubleLogCanonicalDegree v :=
  Iff.rfl

variable {G}

/-- **Special points of a component of positive degree.** If the double of a component has
positive log-canonical degree, then `2 (n(v) + val(v) + c(v)) + n_∂(v) + val_∂(v)` is at most three
times that degree. The extreme cases are a sphere with three special points, of degree `2`, and a
disc with three boundary special points, of degree `1`. -/
theorem two_mul_add_le_three_mul_doubleLogCanonicalDegree_of_pos [Fintype ι] [Fintype κ]
    {v : G.Vertex} (hv : 0 < G.doubleLogCanonicalDegree v) :
    2 * ((G.valence v : ℤ) + G.collapsedValence v + G.numMarkings v) + G.boundaryValence v +
      G.numBoundaryMarkings v ≤ 3 * G.doubleLogCanonicalDegree v := by
  rw [doubleLogCanonicalDegree_def] at hv ⊢
  rcases Nat.eq_zero_or_pos (G.numBoundary v) with h | h
  · rw [boundaryValence_eq_zero_of_numBoundary_eq_zero h,
      numBoundaryMarkings_eq_zero_of_numBoundary_eq_zero h] at hv ⊢
    omega
  · omega

/-- **Number of components of a stable domain.** A stable domain has at most `-2 χ + 2 #ι + #κ`
components. -/
theorem IsStable.card_vertex_le [Fintype ι] [Fintype κ] (hG : G.IsStable) :
    (Fintype.card G.Vertex : ℤ) ≤ -2 * G.eulerChar + 2 * Fintype.card ι + Fintype.card κ := by
  rw [← G.sum_doubleLogCanonicalDegree, ← card_univ, card_eq_sum_ones, Nat.cast_sum,
    Nat.cast_one]
  exact sum_le_sum fun v _ ↦ by have := hG v; omega

/-- **Number of nodes of a stable domain.** A stable domain with `E` interior nodes, `B` boundary
nodes and `C` collapsed circles satisfies `2 E + B + C ≤ -3 χ + 2 #ι + #κ`. For a closed domain of
arithmetic genus `g` this is the classical bound `E ≤ 3 g - 3 + #ι`. -/
theorem IsStable.two_mul_card_edge_add_card_boundaryEdge_add_card_collapsedCircle_le [Fintype ι]
    [Fintype κ] (hG : G.IsStable) :
    2 * (Fintype.card G.Edge : ℤ) + Fintype.card G.BoundaryEdge + Fintype.card G.CollapsedCircle ≤
      -3 * G.eulerChar + 2 * Fintype.card ι + Fintype.card κ := by
  have hsum := sum_le_sum fun v (_ : v ∈ univ) ↦
    two_mul_add_le_three_mul_doubleLogCanonicalDegree_of_pos (hG v)
  simp only [sum_add_distrib, ← mul_sum, ← Nat.cast_sum, sum_valence, sum_boundaryValence,
    sum_collapsedValence, sum_numMarkings, sum_numBoundaryMarkings,
    G.sum_doubleLogCanonicalDegree] at hsum
  push_cast at hsum
  linarith

/-- **Degree of a component of a stable domain.** On a stable domain the degree of each component
is at most `-2 χ + 2 #ι + #κ`, less one for each other component. -/
theorem IsStable.doubleLogCanonicalDegree_add_card_vertex_le [Fintype ι] [Fintype κ]
    (hG : G.IsStable) (v : G.Vertex) :
    G.doubleLogCanonicalDegree v + Fintype.card G.Vertex ≤
      -2 * G.eulerChar + 2 * Fintype.card ι + Fintype.card κ + 1 := by
  rw [← G.sum_doubleLogCanonicalDegree, ← add_sum_erase _ _ (mem_univ v)]
  have hcard : ((univ.erase v).card : ℤ) + 1 = Fintype.card G.Vertex := by
    exact_mod_cast card_erase_add_one (mem_univ v)
  have : ((univ.erase v).card : ℤ) ≤ ∑ w ∈ univ.erase v, G.doubleLogCanonicalDegree w := by
    rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    exact sum_le_sum fun w _ ↦ by have := hG w; omega
  linarith

/-- **Genus and boundary of a component of a stable domain.** Every component of a stable domain
satisfies `4 g(v) + 2 h(v) + #components ≤ -2 χ + 2 #ι + #κ + 5`. -/
theorem IsStable.four_mul_genus_add_two_mul_numBoundary_add_card_vertex_le [Fintype ι]
    [Fintype κ] (hG : G.IsStable) (v : G.Vertex) :
    4 * (G.genus v : ℤ) + 2 * G.numBoundary v + Fintype.card G.Vertex ≤
      -2 * G.eulerChar + 2 * Fintype.card ι + Fintype.card κ + 5 := by
  have := hG.doubleLogCanonicalDegree_add_card_vertex_le v
  rw [doubleLogCanonicalDegree_def] at this
  omega

variable (G)

/-! ### Closed domains -/

section OfDualGraph

/-- A closed nodal curve, with dual graph `G`, as a domain without boundary and without boundary
special points. -/
abbrev ofDualGraph (G : DualGraph.{u} ι) : BorderedDualGraph.{u} ι PEmpty.{w + 1} where
  Vertex := G.Vertex
  Edge := G.Edge
  BoundaryEdge := PEmpty
  CollapsedCircle := PEmpty
  endpoint := G.endpoint
  boundaryEndpoint e := e.elim
  collapsedEndpoint c := c.elim
  genus := G.genus
  numBoundary _ := 0
  marking := G.marking
  boundaryMarking j := j.elim
  numBoundary_boundaryEndpoint_pos e := e.elim
  numBoundary_boundaryMarking_pos j := j.elim

variable (G : DualGraph.{u} ι)

@[simp]
lemma endpoint_ofDualGraph (x : G.Edge) (i : Fin 2) :
    (ofDualGraph.{u, v, w} G).endpoint x i = G.endpoint x i :=
  rfl

@[simp]
lemma ends_ofDualGraph (x : G.Edge) : (ofDualGraph.{u, v, w} G).ends x = G.ends x := by
  rw [ends_def, DualGraph.ends_def, endpoint_ofDualGraph, endpoint_ofDualGraph]

@[simp]
lemma marking_ofDualGraph (i : ι) : (ofDualGraph.{u, v, w} G).marking i = G.marking i :=
  rfl

@[simp]
lemma numBoundary_ofDualGraph (x : G.Vertex) : (ofDualGraph.{u, v, w} G).numBoundary x = 0 :=
  rfl

@[simp]
lemma genus_ofDualGraph (x : G.Vertex) : (ofDualGraph.{u, v, w} G).genus x = G.genus x :=
  rfl

@[simp]
lemma valence_ofDualGraph (x : G.Vertex) : (ofDualGraph.{u, v, w} G).valence x = G.valence x := by
  rw [valence_def, DualGraph.valence_def]

@[simp]
lemma numMarkings_ofDualGraph [Fintype ι] (x : G.Vertex) :
    (ofDualGraph.{u, v, w} G).numMarkings x = G.numMarkings x := by
  rw [numMarkings_def, DualGraph.numMarkings_def]

/-- A closed domain has no boundary nodes. -/
@[simp]
lemma boundaryValence_ofDualGraph (x : G.Vertex) :
    (ofDualGraph.{u, v, w} G).boundaryValence x = 0 :=
  boundaryValence_eq_zero_of_numBoundary_eq_zero (numBoundary_ofDualGraph.{u, v, w} G x)

/-- A closed nodal curve has no collapsed circles. -/
@[simp]
lemma collapsedValence_ofDualGraph (x : G.Vertex) :
    (ofDualGraph.{u, v, w} G).collapsedValence x = 0 := by
  simp [collapsedValence_def]

/-- A closed domain has no boundary special points. -/
@[simp]
lemma numBoundaryMarkings_ofDualGraph (x : G.Vertex) :
    (ofDualGraph.{u, v, w} G).numBoundaryMarkings x = 0 :=
  numBoundaryMarkings_eq_zero_of_numBoundary_eq_zero (numBoundary_ofDualGraph.{u, v, w} G x)

/-- The double of a closed component is two copies of it, so its degree is twice the
log-canonical degree of the component. -/
@[simp]
theorem doubleLogCanonicalDegree_ofDualGraph [Fintype ι] (x : G.Vertex) :
    (ofDualGraph.{u, v, w} G).doubleLogCanonicalDegree x = 2 * G.logCanonicalDegree x := by
  rw [doubleLogCanonicalDegree_def, DualGraph.logCanonicalDegree_def]
  simp only [boundaryValence_ofDualGraph, numBoundaryMarkings_ofDualGraph, valence_ofDualGraph,
    collapsedValence_ofDualGraph, numMarkings_ofDualGraph]
  ring

/-- A closed domain is stable exactly when its dual graph is. -/
@[simp]
theorem isStable_ofDualGraph_iff [Fintype ι] :
    (ofDualGraph.{u, v, w} G).IsStable ↔ G.IsStable := by
  simp only [isStable_iff, DualGraph.isStable_iff, doubleLogCanonicalDegree_ofDualGraph]
  exact forall_congr' fun _ ↦ by omega

/-- A closed connected nodal curve of arithmetic genus `g` smooths to a closed surface of Euler
characteristic `2 - 2 g`. -/
@[simp]
theorem eulerChar_ofDualGraph :
    (ofDualGraph.{u, v, w} G).eulerChar = 2 - 2 * G.arithmeticGenus := by
  have := congrArg (Nat.cast : ℕ → ℤ) G.arithmeticGenus_add_card_vertex
  push_cast at this
  simp only [eulerChar_def, CharP.cast_eq_zero,
    sub_zero, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum,
    Fintype.card_eq_zero]
  linarith

end OfDualGraph

/-! ### Forgetting a special point -/

section Reindex

variable {ι' : Type*} {κ' : Type*}

/-- The domain with its special points reindexed along `e : ι' → ι` and `e' : κ' → κ`: the same
nodal surface, with the `e i`-th interior and the `e' j`-th boundary special point of `G` as its
`i`-th and `j`-th ones. Along `some : ι → Option ι` it forgets the special point `none`. -/
abbrev reindex (e : ι' → ι) (e' : κ' → κ) : BorderedDualGraph.{u} ι' κ' where
  Vertex := G.Vertex
  Edge := G.Edge
  BoundaryEdge := G.BoundaryEdge
  CollapsedCircle := G.CollapsedCircle
  endpoint := G.endpoint
  boundaryEndpoint := G.boundaryEndpoint
  collapsedEndpoint := G.collapsedEndpoint
  genus := G.genus
  numBoundary := G.numBoundary
  marking i := G.marking (e i)
  boundaryMarking j := G.boundaryMarking (e' j)
  numBoundary_boundaryEndpoint_pos := G.numBoundary_boundaryEndpoint_pos
  numBoundary_boundaryMarking_pos j := G.numBoundary_boundaryMarking_pos (e' j)

variable (e : ι' → ι) (e' : κ' → κ)

@[simp]
lemma reindex_id : G.reindex id id = G :=
  rfl

/-- Reindexing twice is reindexing along the composites. -/
@[simp]
lemma reindex_reindex {ι'' : Type*} {κ'' : Type*} (f : ι'' → ι') (f' : κ'' → κ') :
    (G.reindex e e').reindex f f' = G.reindex (e ∘ f) (e' ∘ f') :=
  rfl

@[simp]
lemma endpoint_reindex (x : G.Edge) (i : Fin 2) : (G.reindex e e').endpoint x i = G.endpoint x i :=
  rfl

@[simp]
lemma boundaryEndpoint_reindex (x : G.BoundaryEdge) (i : Fin 2) :
    (G.reindex e e').boundaryEndpoint x i = G.boundaryEndpoint x i :=
  rfl

@[simp]
lemma ends_reindex (x : G.Edge) : (G.reindex e e').ends x = G.ends x := by
  rw [ends_def, ends_def, endpoint_reindex, endpoint_reindex]

@[simp]
lemma boundaryEnds_reindex (x : G.BoundaryEdge) :
    (G.reindex e e').boundaryEnds x = G.boundaryEnds x := by
  rw [boundaryEnds_def, boundaryEnds_def, boundaryEndpoint_reindex, boundaryEndpoint_reindex]

@[simp]
lemma collapsedEndpoint_reindex (c : G.CollapsedCircle) :
    (G.reindex e e').collapsedEndpoint c = G.collapsedEndpoint c :=
  rfl

@[simp]
lemma genus_reindex (x : G.Vertex) : (G.reindex e e').genus x = G.genus x :=
  rfl

@[simp]
lemma numBoundary_reindex (x : G.Vertex) : (G.reindex e e').numBoundary x = G.numBoundary x :=
  rfl

@[simp]
lemma marking_reindex (i : ι') : (G.reindex e e').marking i = G.marking (e i) :=
  rfl

@[simp]
lemma boundaryMarking_reindex (j : κ') :
    (G.reindex e e').boundaryMarking j = G.boundaryMarking (e' j) :=
  rfl

@[simp]
lemma valence_reindex (x : G.Vertex) : (G.reindex e e').valence x = G.valence x := by
  rw [valence_def, valence_def]

@[simp]
lemma boundaryValence_reindex (x : G.Vertex) :
    (G.reindex e e').boundaryValence x = G.boundaryValence x := by
  rw [boundaryValence_def, boundaryValence_def]

@[simp]
lemma collapsedValence_reindex (x : G.Vertex) :
    (G.reindex e e').collapsedValence x = G.collapsedValence x := by
  rw [collapsedValence_def, collapsedValence_def]

/-- Reindexing the special points does not change the Euler characteristic of the smoothing. -/
@[simp]
lemma eulerChar_reindex : (G.reindex e e').eulerChar = G.eulerChar := by
  rw [eulerChar_def, eulerChar_def]

/-- Reindexing only the boundary special points does not change the interior ones on a vertex. -/
@[simp]
lemma numMarkings_reindex_id [Fintype ι] (x : G.Vertex) :
    (G.reindex id e').numMarkings x = G.numMarkings x := by
  simp only [numMarkings_def, id]

/-- Reindexing only the interior special points does not change the boundary ones on a vertex. -/
@[simp]
lemma numBoundaryMarkings_reindex_id [Fintype κ] (x : G.Vertex) :
    (G.reindex e id).numBoundaryMarkings x = G.numBoundaryMarkings x := by
  simp only [numBoundaryMarkings_def, id]

variable {G} in
/-- Reindexing along an equivalence does not change the number of interior special points on a
vertex. -/
@[simp]
theorem numMarkings_reindex_equiv [Fintype ι] [Fintype ι'] (e : ι' ≃ ι) (x : G.Vertex) :
    (G.reindex e e').numMarkings x = G.numMarkings x := by
  simp only [numMarkings_def, card_filter]
  exact e.sum_comp fun i ↦ if G.marking i = x then 1 else 0

variable {G} in
/-- Reindexing along an equivalence does not change the number of boundary special points on a
vertex. -/
@[simp]
theorem numBoundaryMarkings_reindex_equiv [Fintype κ] [Fintype κ'] (e' : κ' ≃ κ) (x : G.Vertex) :
    (G.reindex e e').numBoundaryMarkings x = G.numBoundaryMarkings x := by
  simp only [numBoundaryMarkings_def, card_filter]
  exact e'.sum_comp fun j ↦ if G.boundaryMarking j = x then 1 else 0

/-- Forgetting the interior special point `none` removes it from the vertex carrying it. -/
theorem numMarkings_reindex_some [Fintype ι] (G : BorderedDualGraph.{u} (Option ι) κ)
    (x : G.Vertex) :
    (G.reindex some e').numMarkings x + (if G.marking none = x then 1 else 0) =
      G.numMarkings x := by
  simp only [numMarkings_def, card_filter, Fintype.sum_option]
  omega

/-- Forgetting the boundary special point `none` removes it from the vertex carrying it. -/
theorem numBoundaryMarkings_reindex_some [Fintype κ] (G : BorderedDualGraph.{u} ι (Option κ))
    (x : G.Vertex) :
    (G.reindex e some).numBoundaryMarkings x + (if G.boundaryMarking none = x then 1 else 0) =
      G.numBoundaryMarkings x := by
  simp only [numBoundaryMarkings_def, card_filter, Fintype.sum_option]
  omega

variable {G} in
/-- Reindexing along an equivalence does not change the degrees. -/
@[simp]
theorem doubleLogCanonicalDegree_reindex_equiv [Fintype ι] [Fintype κ] [Fintype ι']
    [Fintype κ'] (e : ι' ≃ ι) (e' : κ' ≃ κ) (x : G.Vertex) :
    (G.reindex e e').doubleLogCanonicalDegree x = G.doubleLogCanonicalDegree x := by
  rw [doubleLogCanonicalDegree_def, doubleLogCanonicalDegree_def, numMarkings_reindex_equiv,
    numBoundaryMarkings_reindex_equiv, genus_reindex, numBoundary_reindex, valence_reindex,
    collapsedValence_reindex, boundaryValence_reindex]

variable {G} in
/-- Reindexing along equivalences preserves stability. -/
@[simp]
theorem isStable_reindex_equiv_iff [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
    (e : ι' ≃ ι) (e' : κ' ≃ κ) : (G.reindex e e').IsStable ↔ G.IsStable := by
  simp only [isStable_iff, doubleLogCanonicalDegree_reindex_equiv]

/-- **Forgetting an interior special point** lowers the degree of the component carrying it by
two and leaves the other degrees unchanged. -/
@[simp]
theorem doubleLogCanonicalDegree_reindex_some_id [Fintype ι] [Fintype κ]
    (G : BorderedDualGraph.{u} (Option ι) κ) (x : G.Vertex) :
    (G.reindex some id).doubleLogCanonicalDegree x =
      G.doubleLogCanonicalDegree x - if G.marking none = x then 2 else 0 := by
  have := G.numMarkings_reindex_some id x
  rw [doubleLogCanonicalDegree_def, doubleLogCanonicalDegree_def, numBoundaryMarkings_reindex_id,
    genus_reindex, numBoundary_reindex, valence_reindex, collapsedValence_reindex,
    boundaryValence_reindex]
  split_ifs at this ⊢ <;> omega

/-- **Forgetting a boundary special point** lowers the degree of the component carrying it by
one and leaves the other degrees unchanged. -/
@[simp]
theorem doubleLogCanonicalDegree_reindex_id_some [Fintype ι] [Fintype κ]
    (G : BorderedDualGraph.{u} ι (Option κ)) (x : G.Vertex) :
    (G.reindex id some).doubleLogCanonicalDegree x =
      G.doubleLogCanonicalDegree x - if G.boundaryMarking none = x then 1 else 0 := by
  have := G.numBoundaryMarkings_reindex_some id x
  rw [doubleLogCanonicalDegree_def, doubleLogCanonicalDegree_def, numMarkings_reindex_id,
    genus_reindex, numBoundary_reindex, valence_reindex, collapsedValence_reindex,
    boundaryValence_reindex]
  split_ifs at this ⊢ <;> omega

end Reindex

/-! ### Smooth connected domains -/

section Smooth

variable (ι κ)

/-- The smooth connected domain of genus `g` with `h` boundary circles, carrying all the special
points: a single component and no nodes. Boundary special points need `h > 0`. -/
abbrev smooth (g h : ℕ) (hκ : Nonempty κ → 0 < h) : BorderedDualGraph.{u} ι κ where
  Vertex := PUnit
  Edge := PEmpty
  BoundaryEdge := PEmpty
  CollapsedCircle := PEmpty
  endpoint e := e.elim
  boundaryEndpoint e := e.elim
  collapsedEndpoint c := c.elim
  genus _ := g
  numBoundary _ := h
  marking _ := PUnit.unit
  boundaryMarking _ := PUnit.unit
  numBoundary_boundaryEndpoint_pos e := e.elim
  numBoundary_boundaryMarking_pos j := hκ ⟨j⟩

variable {ι κ} (g h : ℕ) (hκ : Nonempty κ → 0 < h)

@[simp]
lemma genus_smooth (x : (smooth.{u} ι κ g h hκ).Vertex) : (smooth.{u} ι κ g h hκ).genus x = g :=
  rfl

@[simp]
lemma numBoundary_smooth (x : (smooth.{u} ι κ g h hκ).Vertex) :
    (smooth.{u} ι κ g h hκ).numBoundary x = h :=
  rfl

/-- A smooth domain has no interior nodes. -/
@[simp]
lemma valence_smooth (x : (smooth.{u} ι κ g h hκ).Vertex) :
    (smooth.{u} ι κ g h hκ).valence x = 0 := by
  simp [valence_def]

/-- A smooth domain has no boundary nodes. -/
@[simp]
lemma boundaryValence_smooth (x : (smooth.{u} ι κ g h hκ).Vertex) :
    (smooth.{u} ι κ g h hκ).boundaryValence x = 0 := by
  simp [boundaryValence_def]

/-- A smooth domain has no collapsed circles. -/
@[simp]
lemma collapsedValence_smooth (x : (smooth.{u} ι κ g h hκ).Vertex) :
    (smooth.{u} ι κ g h hκ).collapsedValence x = 0 := by
  simp [collapsedValence_def]

/-- The single component of a smooth domain carries every interior special point. -/
@[simp]
lemma numMarkings_smooth [Fintype ι] (x : (smooth.{u} ι κ g h hκ).Vertex) :
    (smooth.{u} ι κ g h hκ).numMarkings x = Fintype.card ι := by
  simp [numMarkings_def]

/-- The single component of a smooth domain carries every boundary special point. -/
@[simp]
lemma numBoundaryMarkings_smooth [Fintype κ] (x : (smooth.{u} ι κ g h hκ).Vertex) :
    (smooth.{u} ι κ g h hκ).numBoundaryMarkings x = Fintype.card κ := by
  simp [numBoundaryMarkings_def]

/-- The degree of the double of a smooth connected domain is `2 (2 g - 2 + h + #ι) + #κ`. -/
@[simp]
theorem doubleLogCanonicalDegree_smooth [Fintype ι] [Fintype κ]
    (x : (smooth.{u} ι κ g h hκ).Vertex) :
    (smooth.{u} ι κ g h hκ).doubleLogCanonicalDegree x =
      2 * (2 * g - 2 + h + Fintype.card ι) + Fintype.card κ := by
  simp [doubleLogCanonicalDegree_def]

/-- The Euler characteristic of the smooth connected domain of genus `g` with `h` boundary circles
is `2 - 2 g - h`. -/
@[simp]
theorem eulerChar_smooth : (smooth.{u} ι κ g h hκ).eulerChar = 2 - 2 * g - h := by
  rw [eulerChar_def]
  simp

/-- A smooth connected domain of genus `g` with `h` boundary circles is stable exactly when
`2 (2 g - 2 + h + #ι) + #κ > 0`. -/
theorem isStable_smooth_iff [Fintype ι] [Fintype κ] :
    (smooth.{u} ι κ g h hκ).IsStable ↔ 0 < 2 * (2 * (g : ℤ) - 2 + h + Fintype.card ι) +
      Fintype.card κ := by
  simp only [isStable_iff, doubleLogCanonicalDegree_smooth]
  exact ⟨fun H ↦ H PUnit.unit, fun H _ ↦ H⟩

/-- **Stable spheres.** A sphere is stable exactly when it carries at least three special points;
with two, the rotations `z ↦ a z` fix them. -/
theorem isStable_smooth_zero_zero_iff [Fintype ι] [Fintype κ] (hκ : Nonempty κ → 0 < 0) :
    (smooth.{u} ι κ 0 0 hκ).IsStable ↔ 3 ≤ Fintype.card ι := by
  have : Fintype.card κ = 0 := Fintype.card_eq_zero_iff.mpr ⟨fun j ↦ (hκ ⟨j⟩).false⟩
  rw [isStable_smooth_iff, this]
  omega

/-- **Stable discs.** A disc with `n` interior and `n_∂` boundary special points is stable exactly
when `2 n + n_∂ ≥ 3`. So three boundary points, or one interior and one boundary point, stabilize a
disc, while two boundary punctures (the strip) or one interior point do not. -/
theorem isStable_smooth_zero_one_iff [Fintype ι] [Fintype κ] (hκ : Nonempty κ → 0 < 1) :
    (smooth.{u} ι κ 0 1 hκ).IsStable ↔ 3 ≤ 2 * Fintype.card ι + Fintype.card κ := by
  rw [isStable_smooth_iff]
  omega

/-- **Stable annuli.** An annulus is stable exactly when it carries at least one special point;
without one, it rotates. -/
theorem isStable_smooth_zero_two_iff [Fintype ι] [Fintype κ] (hκ : Nonempty κ → 0 < 2) :
    (smooth.{u} ι κ 0 2 hκ).IsStable ↔ 0 < 2 * Fintype.card ι + Fintype.card κ := by
  rw [isStable_smooth_iff]
  omega

end Smooth

/-! ### Smoothing a collapsed circle -/

section SmoothCollapsedCircle

variable [DecidableEq G.CollapsedCircle] (c : G.CollapsedCircle)

/-- The domain obtained from `G` by smoothing the collapsed circle `c`: the interior point to which
`c` has collapsed opens up into a new boundary circle of the component carrying it, and the nodes,
the other collapsed circles and the special points stay as they are. Conversely, `G` is the
degeneration of this domain in which that boundary circle shrinks to a point. -/
abbrev smoothCollapsedCircle : BorderedDualGraph.{u} ι κ where
  Vertex := G.Vertex
  Edge := G.Edge
  BoundaryEdge := G.BoundaryEdge
  CollapsedCircle := {c' : G.CollapsedCircle // c' ≠ c}
  endpoint := G.endpoint
  boundaryEndpoint := G.boundaryEndpoint
  collapsedEndpoint c' := G.collapsedEndpoint c'
  genus := G.genus
  numBoundary x := G.numBoundary x + if G.collapsedEndpoint c = x then 1 else 0
  marking := G.marking
  boundaryMarking := G.boundaryMarking
  numBoundary_boundaryEndpoint_pos e i :=
    (G.numBoundary_boundaryEndpoint_pos e i).trans_le (Nat.le_add_right _ _)
  numBoundary_boundaryMarking_pos j :=
    (G.numBoundary_boundaryMarking_pos j).trans_le (Nat.le_add_right _ _)

@[simp]
lemma endpoint_smoothCollapsedCircle (x : G.Edge) (i : Fin 2) :
    (G.smoothCollapsedCircle c).endpoint x i = G.endpoint x i :=
  rfl

@[simp]
lemma boundaryEndpoint_smoothCollapsedCircle (x : G.BoundaryEdge) (i : Fin 2) :
    (G.smoothCollapsedCircle c).boundaryEndpoint x i = G.boundaryEndpoint x i :=
  rfl

@[simp]
lemma ends_smoothCollapsedCircle (x : G.Edge) :
    (G.smoothCollapsedCircle c).ends x = G.ends x := by
  rw [ends_def, ends_def, endpoint_smoothCollapsedCircle, endpoint_smoothCollapsedCircle]

@[simp]
lemma boundaryEnds_smoothCollapsedCircle (x : G.BoundaryEdge) :
    (G.smoothCollapsedCircle c).boundaryEnds x = G.boundaryEnds x := by
  rw [boundaryEnds_def, boundaryEnds_def, boundaryEndpoint_smoothCollapsedCircle,
    boundaryEndpoint_smoothCollapsedCircle]

@[simp]
lemma marking_smoothCollapsedCircle (i : ι) :
    (G.smoothCollapsedCircle c).marking i = G.marking i :=
  rfl

@[simp]
lemma boundaryMarking_smoothCollapsedCircle (j : κ) :
    (G.smoothCollapsedCircle c).boundaryMarking j = G.boundaryMarking j :=
  rfl

@[simp]
lemma collapsedEndpoint_smoothCollapsedCircle (c' : (G.smoothCollapsedCircle c).CollapsedCircle) :
    (G.smoothCollapsedCircle c).collapsedEndpoint c' = G.collapsedEndpoint c' :=
  rfl

@[simp]
lemma genus_smoothCollapsedCircle (x : G.Vertex) :
    (G.smoothCollapsedCircle c).genus x = G.genus x :=
  rfl

/-- Smoothing the collapsed circle `c` adds a boundary circle to the component carrying it. -/
@[simp]
lemma numBoundary_smoothCollapsedCircle (x : G.Vertex) :
    (G.smoothCollapsedCircle c).numBoundary x =
      G.numBoundary x + if G.collapsedEndpoint c = x then 1 else 0 :=
  rfl

@[simp]
lemma valence_smoothCollapsedCircle (x : G.Vertex) :
    (G.smoothCollapsedCircle c).valence x = G.valence x := by
  rw [valence_def, valence_def]

@[simp]
lemma boundaryValence_smoothCollapsedCircle (x : G.Vertex) :
    (G.smoothCollapsedCircle c).boundaryValence x = G.boundaryValence x := by
  rw [boundaryValence_def, boundaryValence_def]

@[simp]
lemma numMarkings_smoothCollapsedCircle [Fintype ι] (x : G.Vertex) :
    (G.smoothCollapsedCircle c).numMarkings x = G.numMarkings x := by
  rw [numMarkings_def, numMarkings_def]

@[simp]
lemma numBoundaryMarkings_smoothCollapsedCircle [Fintype κ] (x : G.Vertex) :
    (G.smoothCollapsedCircle c).numBoundaryMarkings x = G.numBoundaryMarkings x := by
  rw [numBoundaryMarkings_def, numBoundaryMarkings_def]

/-- Smoothing the collapsed circle `c` removes it from the component carrying it, in additive
form. -/
theorem collapsedValence_smoothCollapsedCircle_add (x : G.Vertex) :
    (G.smoothCollapsedCircle c).collapsedValence x +
      (if G.collapsedEndpoint c = x then 1 else 0) = G.collapsedValence x := by
  simp only [collapsedValence_def, card_filter]
  rw [← add_sum_erase _ _ (mem_univ c), sum_subtype (univ.erase c) (p := (· ≠ c)) (by simp),
    add_comm]

/-- Smoothing the collapsed circle `c` removes it from the component carrying it. -/
@[simp]
theorem collapsedValence_smoothCollapsedCircle (x : G.Vertex) :
    (G.smoothCollapsedCircle c).collapsedValence x =
      G.collapsedValence x - if G.collapsedEndpoint c = x then 1 else 0 := by
  have := G.collapsedValence_smoothCollapsedCircle_add c x
  omega

/-- Smoothing a collapsed circle leaves one collapsed circle fewer. -/
theorem card_collapsedCircle_smoothCollapsedCircle_add_one :
    Fintype.card (G.smoothCollapsedCircle c).CollapsedCircle + 1 =
      Fintype.card G.CollapsedCircle := by
  have := Fintype.card_pos_iff.2 ⟨c⟩
  simp only [Fintype.card_subtype_compl, Fintype.card_unique]
  omega

/-- **Smoothing a collapsed circle preserves the Euler characteristic**: it adds a boundary circle,
lowering the contribution of its component by one, and removes the collapsed circle, which lowered
the Euler characteristic by one. -/
@[simp]
theorem eulerChar_smoothCollapsedCircle :
    (G.smoothCollapsedCircle c).eulerChar = G.eulerChar := by
  have hcard := congrArg (Nat.cast : ℕ → ℤ) (G.card_collapsedCircle_smoothCollapsedCircle_add_one c)
  have hsum : ∑ x, ((if G.collapsedEndpoint c = x then 1 else 0 : ℕ) : ℤ) = 1 := by simp
  push_cast at hcard
  rw [eulerChar_def, eulerChar_def]
  simp only [Nat.cast_add, sub_add_eq_sub_sub, sum_sub_distrib]
  linarith

/-- **Smoothing a collapsed circle preserves the degrees**: on the component carrying it, the
collapsed circle and the new boundary circle both count two in the degree of the double. -/
@[simp]
theorem doubleLogCanonicalDegree_smoothCollapsedCircle [Fintype ι] [Fintype κ] (x : G.Vertex) :
    (G.smoothCollapsedCircle c).doubleLogCanonicalDegree x = G.doubleLogCanonicalDegree x := by
  have := G.collapsedValence_smoothCollapsedCircle_add c x
  rw [doubleLogCanonicalDegree_def, doubleLogCanonicalDegree_def, numBoundary_smoothCollapsedCircle,
    genus_smoothCollapsedCircle, valence_smoothCollapsedCircle,
    boundaryValence_smoothCollapsedCircle, numMarkings_smoothCollapsedCircle,
    numBoundaryMarkings_smoothCollapsedCircle]
  split_ifs at this ⊢ <;> omega

/-- Smoothing a collapsed circle preserves stability. -/
@[simp]
theorem isStable_smoothCollapsedCircle_iff [Fintype ι] [Fintype κ] :
    (G.smoothCollapsedCircle c).IsStable ↔ G.IsStable := by
  simp only [isStable_iff, doubleLogCanonicalDegree_smoothCollapsedCircle]

end SmoothCollapsedCircle

/-! ### An annulus degenerating to a disc -/

/-- The disc with one collapsed circle and one boundary special point, into which an annulus with
one boundary special point degenerates when its other boundary circle shrinks to a point. -/
private abbrev collapsedDisc : BorderedDualGraph.{0} PEmpty.{1} Unit where
  Vertex := Unit
  Edge := PEmpty
  BoundaryEdge := PEmpty
  CollapsedCircle := Unit
  endpoint e := e.elim
  boundaryEndpoint e := e.elim
  collapsedEndpoint _ := ()
  genus _ := 0
  numBoundary _ := 1
  marking i := i.elim
  boundaryMarking _ := ()
  numBoundary_boundaryEndpoint_pos e := e.elim
  numBoundary_boundaryMarking_pos _ := Nat.one_pos

/-- The degenerate disc is stable: the collapsed circle counts like an interior special point, and
one interior and one boundary special point stabilize a disc. Smoothing its collapsed circle gives
the annulus with one boundary special point. -/
example : collapsedDisc.IsStable ∧ (collapsedDisc.smoothCollapsedCircle ()).numBoundary () = 2 := by
  refine ⟨fun ⟨⟩ ↦ ?_, rfl⟩
  rw [doubleLogCanonicalDegree_def, valence_def, boundaryValence_def, collapsedValence_def,
    numMarkings_def, numBoundaryMarkings_def]
  decide

/-- Without its collapsed circle the disc with one boundary special point is not stable: its
automorphisms fixing that point, `z ↦ a * z + b` with `a > 0` on the upper half-plane with the
point at `∞`, form a non-compact group. -/
example : ¬(smooth.{0} PEmpty.{1} Unit 0 1 fun _ ↦ Nat.one_pos).IsStable := by
  simp [isStable_smooth_zero_one_iff]

/-! ### Two spheres joined at a node -/

/-- Two spheres joined at one interior node, each carrying two of four interior special points.
Each sphere has three special points once both branches of the node are counted, so the domain is
stable, although neither sphere would be with its two special points alone. -/
example : (BorderedDualGraph.mk (ι := Fin 4) (κ := PEmpty.{1}) (Fin 2) Unit PEmpty PEmpty
    (fun _ i ↦ i) (fun e ↦ e.elim) (fun c ↦ c.elim) (fun _ ↦ 0) (fun _ ↦ 0)
    (fun i ↦ ⟨i / 2, by omega⟩) (fun j ↦ j.elim) (fun e ↦ e.elim) (fun j ↦ j.elim)).IsStable := by
  refine fun x ↦ ?_
  rw [doubleLogCanonicalDegree_def, valence_def, boundaryValence_def, collapsedValence_def,
    numMarkings_def, numBoundaryMarkings_def]
  fin_cases x <;> decide

end BorderedDualGraph

end TauCeti
