/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Real manifolds with corners are locally connected

Every charted space over a real `ModelWithCorners`, with boundary or corners or without, is
locally connected (`ModelWithCorners.locallyConnectedSpace`). The range of the model is a convex
subset of a normed space, hence locally path-connected (`Convex.locallyPathConnectedSpace`); the
model space is homeomorphic to the range, and a charted space is locally path-connected when its
model space is (`ChartedSpace.locallyPathConnectedSpace`). Locally path-connected spaces are locally
connected.

In particular the connected components of such a manifold are open, so a compact one has finitely
many.
-/

public section

open Set

namespace ModelWithCorners

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- **Real manifolds with corners are locally connected.** Every charted space over a real model
with corners is locally connected. -/
protected theorem locallyConnectedSpace (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] :
    LocallyConnectedSpace M :=
  have := I.convex_range.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace H :=
    I.isClosedEmbedding.isEmbedding.toHomeomorph.symm.locallyPathConnectedSpace
  have := ChartedSpace.locallyPathConnectedSpace H M
  inferInstance

end ModelWithCorners
