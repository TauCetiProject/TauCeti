/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Cohomology of finite oriented graphs

For an `OrientedGraph` with no legs, vertex and edge cochains are all functions to the
coefficient module. The `OrientedGraph.coboundary` uses `LinearMap.funLeft` to take the
difference of the two endpoint evaluations. Its `LinearMap.ker` is `OrientedGraph.H0`, and the
quotient by its `LinearMap.range` is `OrientedGraph.H1`. This is the finite, leg-free case of
Colmez, Dospinescu and Nizioł, *Cohomologie des courbes analytiques p-adiques*, §1.2.
-/

public section

namespace TauCeti

namespace AlgebraicGeometry.Curves

universe u v

/-- A finite oriented graph without legs, specified by its vertex and edge types and the
origin and end of each edge. Loops and parallel edges are allowed. -/
structure OrientedGraph where
  /-- The type of vertices. -/
  Vertex : Type u
  /-- The type of edges. -/
  Edge : Type v
  /-- The vertices form a finite type. -/
  [finite_vertex : Finite Vertex]
  /-- The edges form a finite type. -/
  [finite_edge : Finite Edge]
  /-- The origin of each edge. -/
  src : Edge → Vertex
  /-- The end of each edge. -/
  tgt : Edge → Vertex

namespace OrientedGraph

attribute [instance] finite_vertex finite_edge

variable (G : OrientedGraph)

section

variable (R M : Type*) [Semiring R] [AddCommGroup M] [Module R M]

/-- The coboundary on `M`-valued vertex cochains takes the value at the end of each edge
minus the value at its origin. -/
def coboundary : (G.Vertex → M) →ₗ[R] (G.Edge → M) :=
  LinearMap.funLeft R M G.tgt - LinearMap.funLeft R M G.src

/-- On an edge `e`, the coboundary of `c` is `c (G.tgt e) - c (G.src e)`. -/
@[simp]
theorem coboundary_apply (c : G.Vertex → M) (e : G.Edge) :
    G.coboundary R M c e = c (G.tgt e) - c (G.src e) := by
  rfl

/-- Degree-zero cohomology with coefficients in `M` is the kernel of the coboundary. -/
abbrev H0 : Submodule R (G.Vertex → M) :=
  (G.coboundary R M).ker

/-- A vertex cochain lies in `H0` exactly when it has equal values at the endpoints of
every edge. -/
theorem mem_H0_iff {c : G.Vertex → M} : c ∈ G.H0 R M ↔ ∀ e : G.Edge, c (G.tgt e) = c (G.src e) := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h e
    have he := congrFun h e
    simpa [coboundary_apply, sub_eq_zero] using he
  · intro h
    ext e
    simp [coboundary_apply, h e]

end

/-- Degree-one cohomology with coefficients in `M` is the module of edge cochains modulo
the range of the coboundary. -/
abbrev H1 (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] : Type _ :=
  (G.Edge → M) ⧸ (G.coboundary R M).range

end OrientedGraph

end AlgebraicGeometry.Curves

end TauCeti
