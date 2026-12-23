/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Homotopy
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Basic

/-!
# The edges of a homotopy of simplicial sets

A homotopy from `f` to `g`, for maps `f g : X ⟶ Y` of simplicial sets, moves the image of a vertex
`x` of `X` along an edge from `f x` to `g x`. Mathlib constructs this edge from the combinatorial
form of the homotopy, as `SSet.Edge.ofSimplicialObjectHomotopy`. This file computes it from the
map on the cylinder `X ⊗ Δ[1]`: it is the image of the vertical edge `{x} × Δ[1]`
(`SSet.verticalEdge`).

This is separate from `TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Basic` because Mathlib's
edge is defined in a file on fundamental groupoids, which makes the reflexive quivers underlying
categories available to instance search in every module importing it.

## Main results

* `SSet.Homotopy.ofSimplicialObjectHomotopy_edge_eq`: the edge of a homotopy at a vertex `x` is the
  image of `{x} × Δ[1]`.
-/

public section

open CategoryTheory MonoidalCategory Opposite Simplicial

universe u

namespace SSet.Homotopy

variable {X Y : SSet.{u}} {f g : X ⟶ Y}

/-- The edge along which a homotopy from `f` to `g` moves the image of a vertex `x`, which is
Mathlib's `SSet.Edge.ofSimplicialObjectHomotopy`, is the image of the vertical edge `{x} × Δ[1]` of
the cylinder. -/
lemma ofSimplicialObjectHomotopy_edge_eq (H : SSet.Homotopy f g) (x : X _⦋0⦌) :
    (Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy x).edge =
      H.h.app _ (verticalEdge x) := by
  rw [Edge.ofSimplicialObjectHomotopy_edge, toSimplicialObjectHomotopy_h_apply]
  refine congrArg (H.h.app _) (Prod.ext (verticalEdge_fst x).symm ?_)
  rw [verticalEdge_snd]
  -- Both sides are the edge `0 ⟶ 1` of `Δ[1]`: compare them at its two vertices.
  exact stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl

end SSet.Homotopy
