/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Ordinary cohomology of oriented graphs with legs

An `OrientedGraphWithLegs` records the optional source and target of each edge.
The ordinary `OrientedGraphWithLegs.coboundary` takes the target value minus the source
value on the relatively compact edges, which are exactly the edges with both endpoints.
With module coefficients, its kernel and cokernel are `OrientedGraphWithLegs.cohomologyZero`
and `OrientedGraphWithLegs.cohomologyOne`, respectively. The lemma
`OrientedGraphWithLegs.coboundary_eq_zero_iff` characterizes the kernel by equality of
the values at both endpoints of every relatively compact edge.

This is the ordinary cochain construction of Colmez–Dospinescu–Nizioł,
*Cohomologie des courbes analytiques p-adiques*, §§1.1–1.2 (arXiv:2101.06647).
It does not require local finiteness or finitely many connected components.
-/

public section

namespace Graph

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

/-- The ordinary incidence coboundary with coefficients in an `R`-module `M`.
It takes the difference of the two evaluations on each relatively compact edge of `G`. -/
def coboundary (G : OrientedGraphWithLegs) (R : Type*) [Semiring R] (M : Type*)
    [AddCommGroup M] [Module R M] : (G.Vertex → M) →ₗ[R] (G.CompactEdge → M) :=
  LinearMap.funLeft R M (fun e : G.CompactEdge ↦ (G.target e).get e.property.2) -
    LinearMap.funLeft R M (fun e : G.CompactEdge ↦ (G.source e).get e.property.1)

/-- The ordinary `coboundary` on a relatively compact edge is the value at its target
minus the value at its source. -/
@[simp]
theorem coboundary_apply (G : OrientedGraphWithLegs) (R : Type*) [Semiring R] {M : Type*}
    [AddCommGroup M] [Module R M] (f : G.Vertex → M) (e : G.CompactEdge) :
    G.coboundary R M f e =
      f ((G.target e).get e.property.2) - f ((G.source e).get e.property.1) := by
  simp [coboundary]

/-- If the endpoints of a relatively compact edge are specified by `some` equations,
its `coboundary` is the difference of the values at those vertices. -/
theorem coboundary_apply_of_eq (G : OrientedGraphWithLegs) (R : Type*) [Semiring R] {M : Type*}
    [AddCommGroup M] [Module R M] (f : G.Vertex → M) (e : G.CompactEdge) {s t : G.Vertex}
    (hs : G.source e = some s) (ht : G.target e = some t) :
    G.coboundary R M f e = f t - f s := by
  rw [coboundary_apply, Option.get_of_eq_some _ ht, Option.get_of_eq_some _ hs]

/-- A vertex cochain is in the kernel of the `coboundary` exactly when it takes equal values
at the endpoints of each relatively compact edge. -/
@[simp]
theorem coboundary_eq_zero_iff {G : OrientedGraphWithLegs} (R : Type*) [Semiring R] {M : Type*}
    [AddCommGroup M] [Module R M] {f : G.Vertex → M} :
    G.coboundary R M f = 0 ↔
      ∀ e : G.CompactEdge,
        f ((G.target e).get e.property.2) = f ((G.source e).get e.property.1) := by
  simp only [funext_iff, Pi.zero_apply, coboundary_apply, sub_eq_zero]

/-- Ordinary degree-zero cohomology with coefficients in `M` is the kernel of
`G.coboundary R M`. -/
abbrev cohomologyZero (G : OrientedGraphWithLegs) (R : Type*) [Semiring R] (M : Type*)
    [AddCommGroup M] [Module R M] : Type _ :=
  LinearMap.ker (G.coboundary R M)

/-- Ordinary degree-one cohomology with coefficients in `M` is the quotient of relatively
compact edge cochains by the range of `G.coboundary R M`. -/
abbrev cohomologyOne (G : OrientedGraphWithLegs) (R : Type*) [Ring R] (M : Type*)
    [AddCommGroup M] [Module R M] : Type _ :=
  (G.CompactEdge → M) ⧸ LinearMap.range (G.coboundary R M)

end OrientedGraphWithLegs

end Graph
