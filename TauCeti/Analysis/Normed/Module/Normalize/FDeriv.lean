/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Const
import TauCeti.Analysis.Normed.Module.Normalize

/-!
# The derivative of the normalization map

On a real normed space the normalization `NormedSpace.normalize x = ‖x‖⁻¹ • x` satisfies
`‖normalize y - normalize x‖ ≤ 2 ‖y - x‖ / ‖x‖`, so its derivative at `x` has norm at most
`2 / ‖x‖` (`NormedSpace.norm_fderiv_normalize_le`). The norm need not be differentiable: where
`normalize` is not differentiable, `fderiv` is zero by convention. In particular both sides are zero
at `x = 0` (`NormedSpace.fderiv_normalize_zero`). Since `normalize` is constant along each open ray
from the origin, its derivative at `x` kills `x` (`NormedSpace.fderiv_normalize_apply_self`).
-/

public section

open Filter Metric Topology TauCeti

namespace NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of the normalization `x ↦ ‖x‖⁻¹ • x` at the origin is zero: if `normalize` were
differentiable there, then by continuity `‖normalize y‖ < 1` near `0`, which forces `y = 0`. -/
theorem fderiv_normalize_zero : fderiv ℝ (normalize : E → E) 0 = 0 := by
  by_cases hd : DifferentiableAt ℝ (normalize : E → E) 0
  · have h : (normalize : E → E) =ᶠ[𝓝 0] fun _ ↦ 0 := by
      filter_upwards [hd.continuousAt.norm.eventually_lt_const (by simp : _ < (1 : ℝ))] with y hy
      by_contra hy0
      exact hy.ne (norm_normalize fun h0 ↦ hy0 (by simp [h0]))
    rw [h.fderiv_eq, fderiv_const_apply]
  · exact fderiv_zero_of_not_differentiableAt hd

/-- The normalization is constant along each open ray from the origin, so its derivative at `x`
vanishes in the direction `x`. -/
theorem fderiv_normalize_apply_self (x : E) : fderiv ℝ (normalize : E → E) x x = 0 := by
  by_cases hd : DifferentiableAt ℝ (normalize : E → E) x
  · have hline : HasDerivAt (fun t : ℝ ↦ normalize (x + t • x)) (fderiv ℝ normalize x x) 0 := by
      have := hd.hasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ))
        (((hasDerivAt_id (0 : ℝ)).smul_const x).const_add x) (by simp)
      rw [one_smul] at this
      exact this
    have hconst : (fun t : ℝ ↦ normalize (x + t • x)) =ᶠ[𝓝 0] fun _ ↦ normalize x := by
      filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
      rw [show x + t • x = (1 + t) • x by rw [add_smul, one_smul]]
      exact normalize_smul_of_pos (by linarith) x
    exact hline.unique ((hasDerivAt_const (0 : ℝ) (normalize x)).congr_of_eventuallyEq hconst)
  · simp [fderiv_zero_of_not_differentiableAt hd]

/-- The derivative of the normalization `x ↦ ‖x‖⁻¹ • x` at `x` has norm at most `2 / ‖x‖`. At
`x = 0` both sides are zero. -/
theorem norm_fderiv_normalize_le (x : E) : ‖fderiv ℝ (normalize : E → E) x‖ ≤ 2 / ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [fderiv_normalize_zero]
  refine norm_fderiv_le_of_lip' ℝ (by positivity) ?_
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  have h := norm_mul_dist_sphereDirection_le
    ⟨normalize x, mem_sphere_zero_iff_norm.2 (norm_normalize hx)⟩ y x
  rw [Subtype.dist_eq, dist_eq_norm, coe_sphereDirection_of_ne_zero _ hy,
    coe_sphereDirection_of_ne_zero _ hx] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (norm_pos_iff.2 hx), mul_comm]
  exact h

end NormedSpace
