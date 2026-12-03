/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Operations

/-!
# Oriented graphs with legs

`OrientedGraphWithLegs` records vertices and edges, with two ordered endpoints for each
relatively compact edge and one marked endpoint for each leg.

See Colmez, Dospinescu and Nizioł, *Cohomologie des courbes analytiques p-adiques*, §1.1.
-/

public section

namespace TauCeti

universe u v

/-- An oriented graph with legs. Each relatively compact edge has two endpoints (possibly
equal), and each leg has just one, marked as origin or end. Parallel edges are allowed. -/
structure OrientedGraphWithLegs where
  /-- The type of vertices. -/
  Vertex : Type u
  /-- The type of all edges, including legs. -/
  Edge : Type v
  /-- The set of relatively compact edges; its complement consists of the legs. -/
  compactEdges : Set Edge
  /-- The origin of each relatively compact edge. -/
  src : compactEdges → Vertex
  /-- The end of each relatively compact edge. -/
  tgt : compactEdges → Vertex
  /-- The endpoint of each leg: `Sum.inl` for an origin, `Sum.inr` for an end. -/
  legEndpoint : (↑compactEdgesᶜ : Type v) → Vertex ⊕ Vertex

end TauCeti
