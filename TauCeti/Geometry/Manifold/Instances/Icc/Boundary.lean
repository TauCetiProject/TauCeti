/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Boundary and interior of a closed interval

For `a < b`, a point of the manifold `[a, b]` is a boundary point exactly when it is one of the
two endpoints (`TauCeti.Icc_isBoundaryPoint_iff`), and an interior point exactly when it lies
strictly between them (`TauCeti.Icc_isInteriorPoint_iff`). A point of a rectangle
`[a, b] × [c, d]` is a boundary point exactly when one of its coordinates is an endpoint
(`TauCeti.mem_boundary_Icc_prod_iff`).

Boundary constructions on an `(n + 1)`-dimensional manifold, such as boundary defining functions,
specialize at `n = 0` to the model `𝓡∂ (0 + 1)`. Mathlib's interval charts are stated for the model
`𝓡∂ 1`, which instance search does not identify with `𝓡∂ (0 + 1)`, so this file also provides the
same charts and manifold structure at the model dimension `0 + 1`
(`TauCeti.instChartedSpaceIccZeroAddOne`, `TauCeti.instIsManifoldIccZeroAddOne`). For these charts
the manifold boundary of the unit interval is `{0, 1}` (`TauCeti.boundary_unitInterval`), and a
point of `[a, b]` lies in it exactly when it is an endpoint (`TauCeti.mem_boundary_Icc_iff`).

The manifold boundary of a rectangle `[a, b] × [c, d]`, the union of its four sides, is connected
(`TauCeti.isConnected_boundary_Icc_prod`): consecutive sides meet at the corners.
-/

public section

noncomputable section

open Set
open scoped Manifold ContDiff Fact.Manifold

namespace TauCeti

variable {a b : ℝ} [Fact (a < b)]

/-- The interval charts of `[a, b]`, with the model dimension written as the successor `0 + 1`
used by boundary constructions on `(n + 1)`-dimensional manifolds. -/
instance instChartedSpaceIccZeroAddOne : ChartedSpace (EuclideanHalfSpace (0 + 1)) (Icc a b) :=
  instIccChartedSpace a b

/-- The interval `[a, b]` is an analytic manifold for the charts
`instChartedSpaceIccZeroAddOne`. -/
instance instIsManifoldIccZeroAddOne {k : ℕ∞ω} : IsManifold (𝓡∂ (0 + 1)) k (Icc a b) :=
  instIsManifoldIcc a b

/-- The manifold boundary of the unit interval `[0, 1]`, for its interval charts at the model
dimension `0 + 1` (`TauCeti.instChartedSpaceIccZeroAddOne`), is `{0, 1}`. -/
theorem boundary_unitInterval : (𝓡∂ (0 + 1)).boundary unitInterval = {0, 1} :=
  boundary_Icc

/-- A point of `[a, b]` lies in the manifold boundary, for the interval charts at the model
dimension `0 + 1` (`TauCeti.instChartedSpaceIccZeroAddOne`), exactly when it is `⊥` or `⊤`. -/
@[simp]
theorem mem_boundary_Icc_iff (z : Icc a b) :
    z ∈ (𝓡∂ (0 + 1)).boundary (Icc a b) ↔ z = ⊥ ∨ z = ⊤ :=
  Set.ext_iff.1 boundary_Icc z

/-- A point of `[a, b]` is a manifold boundary point exactly when it is one of the endpoints. -/
@[simp]
theorem Icc_isBoundaryPoint_iff (x : Icc a b) :
    (𝓡∂ 1).IsBoundaryPoint x ↔ (x : ℝ) = a ∨ (x : ℝ) = b :=
  (Set.ext_iff.1 boundary_Icc x).trans <| by simp [Subtype.ext_iff]

/-- A point of `[a, b]` is a manifold interior point exactly when it lies strictly between the
endpoints. -/
@[simp]
theorem Icc_isInteriorPoint_iff (x : Icc a b) :
    (𝓡∂ 1).IsInteriorPoint x ↔ a < (x : ℝ) ∧ (x : ℝ) < b := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, Icc_isBoundaryPoint_iff]
  obtain ⟨ha, hb⟩ := x.property
  constructor
  · intro h
    push Not at h
    exact ⟨ha.lt_of_ne' h.1, hb.lt_of_ne h.2⟩
  · rintro ⟨ha', hb'⟩ (h | h) <;> linarith

/-- A point of a rectangle `[a, b] × [c, d]` lies on its manifold boundary exactly when one of its
coordinates is an endpoint of its interval. -/
theorem mem_boundary_Icc_prod_iff {c d : ℝ} [Fact (c < d)] (p : Icc a b × Icc c d) :
    p ∈ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Icc a b × Icc c d) ↔
      (p.1 : ℝ) = a ∨ (p.1 : ℝ) = b ∨ (p.2 : ℝ) = c ∨ (p.2 : ℝ) = d := by
  rw [ModelWithCorners.boundary_prod, boundary_Icc, boundary_Icc]
  simp only [Set.prod, mem_union, mem_ofPred_eq, mem_univ, mem_insert_iff, mem_singleton_iff,
    true_and, and_true, Subtype.ext_iff, Set.Icc.coe_bot, Set.Icc.coe_top]
  tauto

/-- The manifold boundary of a rectangle `[a, b] × [c, d]`, the union of its four sides, is
connected. -/
theorem isConnected_boundary_Icc_prod {c d : ℝ} [Fact (c < d)] :
    IsConnected (((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Icc a b × Icc c d)) := by
  have hab : Fact (a ≤ b) := ⟨(Fact.out : a < b).le⟩
  have hcd : Fact (c ≤ d) := ⟨(Fact.out : c < d).le⟩
  have : ConnectedSpace (Icc a b) := isConnected_iff_connectedSpace.1 (isConnected_Icc hab.out)
  have : ConnectedSpace (Icc c d) := isConnected_iff_connectedSpace.1 (isConnected_Icc hcd.out)
  -- The four sides, joined at the corners `(a, c)`, `(b, c)` and `(b, d)`.
  have hsides : ((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Icc a b × Icc c d) =
      (({⊥} ×ˢ univ ∪ univ ×ˢ {⊥}) ∪ {⊤} ×ˢ univ) ∪ univ ×ˢ {⊤} := by
    rw [ModelWithCorners.boundary_prod, boundary_Icc, boundary_Icc]
    ext ⟨x, y⟩
    simp only [Set.prod, mem_union, mem_ofPred_eq, mem_univ, mem_insert_iff, mem_singleton_iff,
      mem_prod, true_and, and_true]
    tauto
  rw [hsides]
  refine IsConnected.union ⟨(⊤, ⊤), by simp⟩ ?_ (isConnected_univ.prod isConnected_singleton)
  refine IsConnected.union ⟨(⊤, ⊥), by simp⟩ ?_ (isConnected_singleton.prod isConnected_univ)
  exact IsConnected.union ⟨(⊥, ⊥), by simp⟩ (isConnected_singleton.prod isConnected_univ)
    (isConnected_univ.prod isConnected_singleton)

end TauCeti
