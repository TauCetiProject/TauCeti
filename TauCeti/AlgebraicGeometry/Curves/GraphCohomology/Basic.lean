/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pi.Hom
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Ordinary cohomology of oriented graphs with legs

An `OrientedGraphWithLegs` records the optional source and target of each edge.
The ordinary `OrientedGraphWithLegs.coboundary` takes the target value minus the source
value on the relatively compact edges, which are exactly the edges with both endpoints.
Its kernel and cokernel are `OrientedGraphWithLegs.cohomologyZero` and
`OrientedGraphWithLegs.cohomologyOne`, respectively.

This is the ordinary cochain construction of Colmez–Dospinescu–Nizioł,
*Cohomologie des courbes analytiques p-adiques*, §§1.1–1.2 (arXiv:2101.06647).
It does not require local finiteness or finitely many connected components.
-/

public section

namespace TauCeti.AlgebraicGeometry.Curves

universe u v

/-- An oriented graph with legs has an optional `source` and `target` for every edge.
Each edge has at least one endpoint; a leg has exactly one. Loops and parallel edges
are allowed. -/
structure OrientedGraphWithLegs where
  /-- The type of vertices. -/
  Vertex : Type u
  /-- The type of edges, including legs. -/
  Edge : Type v
  /-- The source of an edge, if present. -/
  source : Edge → Option Vertex
  /-- The target of an edge, if present. -/
  target : Edge → Option Vertex
  /-- An edge cannot lack both its source and its target. -/
  source_or_target (e : Edge) : (source e).isSome ∨ (target e).isSome

namespace OrientedGraphWithLegs

/-- Relatively compact edges of `G` are the edges with both endpoints present. -/
abbrev CompactEdge (G : OrientedGraphWithLegs) :=
  {e : G.Edge // (G.source e).isSome ∧ (G.target e).isSome}

/-- The ordinary incidence coboundary with coefficients in an abelian group `A`.
It takes the difference of the two evaluations on each relatively compact edge of `G`. -/
def coboundary (G : OrientedGraphWithLegs) (A : Type*) [AddCommGroup A] :
    (G.Vertex → A) →+ (G.CompactEdge → A) :=
  AddMonoidHom.pi fun e ↦
    Pi.evalAddMonoidHom (fun _ ↦ A) ((G.target e).get e.property.2) -
      Pi.evalAddMonoidHom (fun _ ↦ A) ((G.source e).get e.property.1)

/-- The ordinary `coboundary` on a relatively compact edge is the value at its target
minus the value at its source. -/
@[simp]
theorem coboundary_apply (G : OrientedGraphWithLegs) {A : Type*} [AddCommGroup A]
    (f : G.Vertex → A) (e : G.CompactEdge) :
    G.coboundary A f e = f ((G.target e).get e.property.2) - f ((G.source e).get e.property.1) := by
  rw [coboundary, AddMonoidHom.pi_apply, AddMonoidHom.sub_apply]
  simp only [Pi.evalAddMonoidHom_apply]

/-- Ordinary degree-zero cohomology with coefficients in `A` is the kernel of
`G.coboundary A`. -/
abbrev cohomologyZero (G : OrientedGraphWithLegs) (A : Type*) [AddCommGroup A] : Type _ :=
  AddMonoidHom.ker (G.coboundary A)

/-- Ordinary degree-one cohomology with coefficients in `A` is the quotient of relatively
compact edge cochains by the range of `G.coboundary A`. -/
abbrev cohomologyOne (G : OrientedGraphWithLegs) (A : Type*) [AddCommGroup A] : Type _ :=
  (G.CompactEdge → A) ⧸ AddMonoidHom.range (G.coboundary A)

end OrientedGraphWithLegs

end TauCeti.AlgebraicGeometry.Curves
