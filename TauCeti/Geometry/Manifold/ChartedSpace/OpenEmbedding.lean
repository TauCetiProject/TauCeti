/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Preferred charts lifted along open embeddings

If an open embedding carries the preferred chart at a point to the preferred chart at
its image, one can compute coordinates and coordinate representatives in the source space.
-/

public section

open Topology

namespace Topology.IsOpenEmbedding

variable {H X Y : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  [TopologicalSpace Y] [ChartedSpace H Y] {e : X → Y} {x : X}
  (he : IsOpenEmbedding e)
  (h : let : Nonempty H := ⟨chartAt H x x⟩
       chartAt H (e x) = (chartAt H x).lift_openEmbedding he)

include h

/-- In a preferred chart lifted along an open embedding, every image point has the
coordinates of its preimage in the original chart. -/
theorem chartAt_apply_of_eq_lift_openEmbedding (y : X) :
    chartAt H (e x) (e y) = chartAt H x y := by
  let : Nonempty H := ⟨chartAt H x x⟩
  rw [h, OpenPartialHomeomorph.lift_openEmbedding_apply]

/-- A function in the lifted preferred chart has the same coordinate representative as
its restriction along the embedding in the original chart. -/
theorem comp_chartAt_symm_of_eq_lift_openEmbedding {A : Sort*} (f : Y → A) :
    f ∘ (chartAt H (e x)).symm = (f ∘ e) ∘ (chartAt H x).symm := by
  let : Nonempty H := ⟨chartAt H x x⟩
  rw [h, OpenPartialHomeomorph.lift_openEmbedding_symm, Function.comp_assoc]

end Topology.IsOpenEmbedding
