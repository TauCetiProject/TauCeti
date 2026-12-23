/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import TauCeti.Topology.MetricSpace.Length
import TauCeti.Algebra.AddCircle
import TauCeti.Analysis.Normed.Group.AddCircle

/-!
# The circle is a geodesic space

On `AddCircle p`, with its arc-length metric, a shortest arc from `x` to `y` is `s ↦ x + s t`, where
`t` is a real representative of `y - x` with the smallest absolute value. Hence `AddCircle p` is a
geodesic space. For `p > 0` the shortest arcs are not unique: from `0` to its antipode `p / 2` there
are two, the half-circles `s ↦ s` and `s ↦ -s` for `0 ≤ s ≤ p / 2`, which meet only at their ends.

## Main results

* `AddCircle.instIsGeodesicSpace`: `AddCircle p` is a geodesic space.
* `AddCircle.image_Icc_inter_image_neg_Icc`: the two half-circles from `0` to its antipode meet
  only at their ends.
-/

public section

namespace AddCircle

open Set TauCeti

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

/-- The two half-circles from `0` to its antipode meet only in these two points. For `p = 0` they
are both reduced to the point `0`. -/
theorem image_Icc_inter_image_neg_Icc (hp : 0 ≤ p) :
    (fun s : ℝ => (s : AddCircle p)) '' Icc 0 (p / 2) ∩
      (fun s : ℝ => -(s : AddCircle p)) '' Icc 0 (p / 2) = {0, ((p / 2 : ℝ) : AddCircle p)} := by
  have h0 : (0 : ℝ) ∈ Icc 0 (p / 2) := left_mem_Icc.2 (by positivity)
  have h1 : p / 2 ∈ Icc 0 (p / 2) := right_mem_Icc.2 (by positivity)
  have hneg : -((p / 2 : ℝ) : AddCircle p) = (p / 2 : ℝ) := by
    rw [← coe_neg, coe_neg_period_div_two]
  refine Subset.antisymm ?_ (pair_subset ⟨⟨0, h0, by simp⟩, 0, h0, by simp⟩
    ⟨⟨_, h1, rfl⟩, _, h1, hneg⟩)
  rintro _ ⟨⟨s, hs, rfl⟩, t, ht, hst⟩
  have hts : ((t + s : ℝ) : AddCircle p) = 0 := by
    rw [coe_add, ← neg_eq_iff_add_eq_zero]
    exact hst
  -- `t + s` lies in `[0, p]` and vanishes on the circle, so it is `0` or `p`
  rcases (add_le_add ht.2 hs.2).lt_or_eq with h | h
  · have : Fact (0 < p) := ⟨by grind⟩
    have hts' := (coe_eq_zero_iff_of_mem_Ico (p := p) (a := t + s) (by grind)).1 hts
    have hs' : s = 0 := by grind
    simp [hs']
  · have hs' : s = p / 2 := by grind
    simp [hs']

end AddCircle
