/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Meromorphic
import TauCeti.Geometry.Manifold.ChartedSpace.OpenEmbedding

/-!
# Meromorphy under an open embedding

If an open embedding lifts the preferred chart at a point to the preferred chart at its image,
restriction along the embedding preserves meromorphy and meromorphic order there.
-/

public section

open TauCeti TauCeti.RiemannSurface

namespace Topology.IsOpenEmbedding

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y]

variable {e : X → Y} {x : X}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : Y → E}

/-- Restriction along an open embedding preserves and reflects meromorphy at a point
whose preferred chart lifts to the preferred chart at its image. -/
theorem meromorphicAt_iff_of_chartAt_eq_lift_openEmbedding (he : IsOpenEmbedding e)
    (h : chartAt ℂ (e x) = (chartAt ℂ x).lift_openEmbedding he) :
    RiemannSurface.MeromorphicAt f (e x) ↔ RiemannSurface.MeromorphicAt (f ∘ e) x := by
  rw [meromorphicAt_def, meromorphicAt_def,
    he.comp_chartAt_symm_of_eq_lift_openEmbedding h f,
    he.chartAt_apply_of_eq_lift_openEmbedding h]

/-- Restriction along an open embedding preserves the order at a point whose preferred
chart lifts to the preferred chart at its image. -/
theorem meromorphicOrderAt_eq_of_chartAt_eq_lift_openEmbedding (he : IsOpenEmbedding e)
    (h : chartAt ℂ (e x) = (chartAt ℂ x).lift_openEmbedding he) :
    RiemannSurface.meromorphicOrderAt f (e x) = RiemannSurface.meromorphicOrderAt (f ∘ e) x := by
  rw [meromorphicOrderAt_def, meromorphicOrderAt_def,
    he.comp_chartAt_symm_of_eq_lift_openEmbedding h f,
    he.chartAt_apply_of_eq_lift_openEmbedding h]

end Topology.IsOpenEmbedding
