/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real
import TauCeti.Topology.Maps.IsOpenEmbedding

/-!
# Images of closed balls under open embeddings

An open embedding of a real normed space carries the open ball to the interior of the image of the
closed ball (`Topology.IsOpenEmbedding.interior_image_closedBall`). If the space is
finite-dimensional and the target is Hausdorff, it carries the sphere to the frontier of that image
(`Topology.IsOpenEmbedding.frontier_image_closedBall`).
-/

public section

open Metric Set Topology

namespace Topology.IsOpenEmbedding

variable {Y : Type*} [TopologicalSpace Y] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {e : E → Y}

/-- An open embedding of a real normed space carries the open ball to the interior of the image of
the closed ball. -/
theorem interior_image_closedBall (he : IsOpenEmbedding e) (c : E) {r : ℝ} (hr : r ≠ 0) :
    interior (e '' closedBall c r) = e '' ball c r := by
  rw [he.interior_image, interior_closedBall _ hr]

/-- An open embedding of a finite-dimensional real normed space into a Hausdorff space carries the
sphere to the frontier of the image of the closed ball. -/
theorem frontier_image_closedBall [ProperSpace E] [T2Space Y] (he : IsOpenEmbedding e) (c : E)
    {r : ℝ} (hr : r ≠ 0) : frontier (e '' closedBall c r) = e '' sphere c r := by
  have hc : IsClosed (e '' closedBall c r) :=
    ((isCompact_closedBall c r).image he.continuous).isClosed
  rw [he.frontier_image (hc.closure_eq.trans_subset (image_subset_range _ _)),
    frontier_closedBall _ hr]

end Topology.IsOpenEmbedding
