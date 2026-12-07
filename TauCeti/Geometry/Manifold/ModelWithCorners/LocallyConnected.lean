/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Real manifolds with corners are locally connected

Every charted space over a real `ModelWithCorners`, with boundary or corners or without, is
locally connected (`ModelWithCorners.locallyConnectedSpace`). The range of the model is convex, so
its intersections with balls are convex, hence preconnected, and they form a basis of
neighbourhoods in the range; the model space is homeomorphic to the range, and a charted space is
locally connected when its model space is (`ChartedSpace.locallyConnectedSpace`).

In particular the connected components of such a manifold are open, so a compact one has finitely
many.
-/

public section

open Set Metric

namespace ModelWithCorners

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- The range of a real model with corners is locally connected. -/
theorem locallyConnectedSpace_range (I : ModelWithCorners ℝ E H) :
    LocallyConnectedSpace (range I) := by
  refine locallyConnectedSpace_of_connected_bases (fun z r ↦ ball z r) (fun _ r ↦ 0 < r)
    (fun _ ↦ nhds_basis_ball) fun z r _ ↦ ?_
  -- Read in `E`, a ball of the range is the intersection of the convex range with a ball.
  have hball : ball z r = ((↑) : range I → E) ⁻¹' ball (z : E) r := rfl
  rw [hball, ← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe]
  exact (I.convex_range.inter (convex_ball _ _)).isPreconnected

/-- **Real manifolds with corners are locally connected.** Every charted space over a real model
with corners is locally connected. -/
protected theorem locallyConnectedSpace (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] :
    LocallyConnectedSpace M :=
  have := I.locallyConnectedSpace_range
  have : LocallyConnectedSpace H :=
    I.isClosedEmbedding.isEmbedding.toHomeomorph.locallyConnectedSpace
  ChartedSpace.locallyConnectedSpace H M

end ModelWithCorners
