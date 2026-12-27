/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.NormalCone.Basic
public import TauCeti.Analysis.InnerProductSpace.Projection.MetricProj

import TauCeti.Analysis.InnerProductSpace.Projection.Minimal

/-!
# Nearest points of a convex set and its normal cones

Let `C` be a convex set in a real inner product space and `x ∈ C`. The normal cone
`TauCeti.normalCone C x` consists of continuous linear functionals; a vector `u` is *normal* to
`C` at `x` when the functional `innerSL ℝ u = ⟪u, ·⟫` lies in it, that is when `⟪u, v - x⟫ ≤ 0`
for every `v ∈ C`. The normal vectors at `x` are the displacements from `x` to the points that
have `x` as a nearest point of `C`: `u` is normal at `x` exactly when `x` is a nearest point of
`C` to `x + γ • u`, for any one `γ > 0`.

When `C` is complete, in particular when it is closed in a Hilbert space, this describes the
metric projection `TauCeti.metricProj C`: the points projecting to `x` are those of `x + N`, where
`N` is the cone of vectors normal to `C` at `x`. This is how projections enter optimality
conditions: a constrained first-order condition `-g ∈ N_C(x)` is the fixed-point equation
`metricProj C (x - γ • g) = x`.

## Main results

* `Convex.isMinOn_norm_sub_iff_innerSL_sub_mem_normalCone`: `x` is a nearest point of `C` to `p`
  if and only if `p - x` is normal to `C` at `x`.
* `Convex.innerSL_mem_normalCone_iff_isMinOn`: for `γ > 0`, `u` is normal to `C` at `x` if and
  only if `x` is a nearest point of `C` to `x + γ • u`.
* `IsComplete.metricProj_eq_iff_innerSL_sub_mem_normalCone` and
  `IsComplete.innerSL_mem_normalCone_iff_metricProj_eq`: the same for the metric projection onto a
  complete convex set.

## References

* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, Proposition 6.47, p. 127.
-/

public section

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {C : Set E} {x p u : E} {γ : ℝ}

namespace Convex

/-- **Nearest points and normal cones.** A point `x` of a convex set `C` in a real inner product
space is a nearest point of `C` to `p` if and only if `p - x` is normal to `C` at `x`. Neither
completeness nor closedness is needed. -/
theorem isMinOn_norm_sub_iff_innerSL_sub_mem_normalCone (hC : Convex ℝ C) (hx : x ∈ C) :
    IsMinOn (fun c ↦ ‖p - c‖) C x ↔ innerSL ℝ (p - x) ∈ normalCone C x := by
  simp only [hC.isMinOn_norm_sub_iff_real_inner_le_zero hx, mem_normalCone_iff,
    innerSL_apply_apply]

/-- **Normal vectors as displacements from nearest points.** For a convex set `C` in a real inner
product space, `x ∈ C` and `γ > 0`, the vector `u` is normal to `C` at `x` if and only if `x` is a
nearest point of `C` to `x + γ • u`. -/
theorem innerSL_mem_normalCone_iff_isMinOn (hC : Convex ℝ C) (hx : x ∈ C) (hγ : 0 < γ) :
    innerSL ℝ u ∈ normalCone C x ↔ IsMinOn (fun c ↦ ‖x + γ • u - c‖) C x := by
  simp only [hC.isMinOn_norm_sub_iff_innerSL_sub_mem_normalCone hx, add_sub_cancel_left,
    map_smul, mem_normalCone_iff, smul_apply, smul_nonpos_iff_nonpos_of_pos_left hγ]

end Convex

namespace IsComplete

/-- **Fibres of the metric projection.** For a complete convex set `C` and `x ∈ C`, the metric
projection onto `C` sends `p` to `x` if and only if `p - x` is normal to `C` at `x`. -/
theorem metricProj_eq_iff_innerSL_sub_mem_normalCone (hc : IsComplete C) (hC : Convex ℝ C)
    (hx : x ∈ C) : metricProj C p = x ↔ innerSL ℝ (p - x) ∈ normalCone C x := by
  rw [← isMinOn_norm_sub_iff_metricProj_eq hc hC hx,
    hC.isMinOn_norm_sub_iff_innerSL_sub_mem_normalCone hx]

/-- For a complete convex set `C`, `x ∈ C` and `γ > 0`, the vector `u` is normal to `C` at `x` if
and only if the metric projection onto `C` sends `x + γ • u` to `x`. -/
theorem innerSL_mem_normalCone_iff_metricProj_eq (hc : IsComplete C) (hC : Convex ℝ C)
    (hx : x ∈ C) (hγ : 0 < γ) :
    innerSL ℝ u ∈ normalCone C x ↔ metricProj C (x + γ • u) = x := by
  rw [hC.innerSL_mem_normalCone_iff_isMinOn hx hγ, isMinOn_norm_sub_iff_metricProj_eq hc hC hx]

end IsComplete
