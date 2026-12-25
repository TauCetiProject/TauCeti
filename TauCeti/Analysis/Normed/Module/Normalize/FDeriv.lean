/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.Normalize
import TauCeti.Analysis.Normed.Module.Normalize

/-!
# The derivative of the normalization map

On a real normed space the normalization `NormedSpace.normalize x = ‖x‖⁻¹ • x` satisfies
`‖normalize y - normalize x‖ ≤ 2 ‖y - x‖ / ‖x‖`, so its derivative at `x ≠ 0` has norm at most
`2 / ‖x‖` (`NormedSpace.norm_fderiv_normalize_le`). The norm need not be differentiable: where
`normalize` is not differentiable, `fderiv` is zero by convention.
-/

public section

open Filter Metric Topology TauCeti

namespace NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of the normalization `x ↦ ‖x‖⁻¹ • x` at `x ≠ 0` has norm at most `2 / ‖x‖`. -/
theorem norm_fderiv_normalize_le {x : E} (hx : x ≠ 0) :
    ‖fderiv ℝ (normalize : E → E) x‖ ≤ 2 / ‖x‖ := by
  refine norm_fderiv_le_of_lip' ℝ (by positivity) ?_
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  have h := norm_mul_dist_sphereDirection_le
    ⟨normalize x, mem_sphere_zero_iff_norm.2 (norm_normalize hx)⟩ y x
  rw [Subtype.dist_eq, dist_eq_norm, coe_sphereDirection_of_ne_zero _ hy,
    coe_sphereDirection_of_ne_zero _ hx] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (norm_pos_iff.2 hx), mul_comm]
  exact h

end NormedSpace
