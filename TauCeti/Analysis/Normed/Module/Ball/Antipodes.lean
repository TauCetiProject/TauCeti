/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Distance between antipodes

`TauCeti.dist_self_neg_sphere` computes the distance between antipodes of a sphere in a real
normed space.
-/

public section

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Antipodal points of a sphere of radius `r` about zero are at distance `2 r`. -/
theorem dist_self_neg_sphere {r : ℝ} (x : Metric.sphere (0 : E) r) : dist x (-x) = 2 * r := by
  simp [Subtype.dist_eq, dist_eq_norm, ← two_smul ℝ, norm_smul]

end TauCeti
