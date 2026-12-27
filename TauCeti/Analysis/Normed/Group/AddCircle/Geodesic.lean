/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import TauCeti.Topology.MetricSpace.Length
import TauCeti.Analysis.Normed.Group.AddCircle

/-!
# The circle is a geodesic space

On `AddCircle p`, with its arc-length metric, a shortest arc from `x` to `y` is `s ↦ x + s t`, where
`t` is a real representative of `y - x` with the smallest absolute value. Hence `AddCircle p` is a
geodesic space. For `p > 0` the shortest arcs are not unique: from `0` to its antipode `p / 2` there
are two, the half-circles `s ↦ s` and `s ↦ -s` for `0 ≤ s ≤ p / 2`, which meet only at their ends
(`AddCircle.image_Icc_inter_image_neg_Icc`).

## Main results

* `AddCircle.instIsGeodesicSpace`: `AddCircle p` is a geodesic space.
-/

public section

namespace AddCircle

open TauCeti

variable {p : ℝ}

/-- The circle, with its arc-length metric, is a geodesic space. For `p = 0` it is a copy of
`ℝ`. -/
instance instIsGeodesicSpace : IsGeodesicSpace (AddCircle p) where
  exists_isGeodesicSegment x y := by
    obtain ⟨t, ht, htn⟩ := (y - x).exists_coe_eq_and_abs_eq_norm
    refine ⟨fun s => x + ((s * t : ℝ) : AddCircle p), isGeodesicSegment_of_dist_le (by simp)
      (by simp [ht]) fun r _ s _ hrs => ?_⟩
    have hnorm : (s - r) * dist x y = ‖(s - r) * t‖ := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.2 hrs), htn, dist_comm,
        dist_eq_norm]
    rw [hnorm, dist_add_left, dist_comm, dist_eq_norm, ← coe_sub, ← sub_mul]
    exact QuotientAddGroup.norm_mk_le_norm

end AddCircle
