/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import TauCeti.Analysis.Normed.Module.Normalize

/-!
# The derivative of the normalization map

On a real normed space the normalization `NormedSpace.normalize x = ‖x‖⁻¹ • x` satisfies
`‖normalize y - normalize x‖ ≤ 2 ‖y - x‖ / ‖x‖`, so its derivative at `x` has norm at most
`2 / ‖x‖` (`NormedSpace.norm_fderiv_normalize_le`). The norm need not be differentiable: where
`normalize` is not differentiable, `fderiv` is zero by convention. In particular both sides are zero
at `x = 0` (`NormedSpace.fderiv_normalize_zero`). Since `normalize` is constant along each open ray
from the origin, its derivative at `x` kills `x` (`NormedSpace.fderiv_normalize_apply_self`).
Where the norm is differentiable, differentiating `v = ‖v‖ • normalize v` shows that the kernel of
the derivative at `x` is exactly the line `ℝ ∙ x` (`NormedSpace.ker_fderiv_normalize`), so the
derivative is injective along any affine subspace through `x` that misses the origin
(`NormedSpace.eq_zero_of_fderiv_normalize_apply_eq_zero`).
-/

public section

open Filter Metric Topology TauCeti

namespace NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of the normalization `x ↦ ‖x‖⁻¹ • x` at the origin is zero. -/
@[simp]
theorem fderiv_normalize_zero : fderiv ℝ (normalize : E → E) 0 = 0 := by
  -- If `normalize` were differentiable at `0`, then by continuity `‖normalize y‖ < 1` near `0`,
  -- which forces `y = 0`.
  by_cases hd : DifferentiableAt ℝ (normalize : E → E) 0
  · have h : (normalize : E → E) =ᶠ[𝓝 0] fun _ ↦ 0 := by
      filter_upwards [hd.continuousAt.norm.eventually_lt_const (by simp : _ < (1 : ℝ))] with y hy
      by_contra hy0
      exact hy.ne (norm_normalize fun h0 ↦ hy0 (by simp [h0]))
    rw [h.fderiv_eq, fderiv_const_apply]
  · exact fderiv_zero_of_not_differentiableAt hd

/-- The normalization is constant along each open ray from the origin, so its derivative at `x`
vanishes in the direction `x`. -/
@[simp]
theorem fderiv_normalize_apply_self (x : E) : fderiv ℝ (normalize : E → E) x x = 0 := by
  by_cases hd : DifferentiableAt ℝ (normalize : E → E) x
  · -- Euler's identity for the degree-zero homogeneous map `normalize`.
    have hhom : (fun t : ℝ ↦ normalize (t • x)) =ᶠ[𝓝 1] fun _ ↦ (1 : ℝ) • normalize x := by
      filter_upwards [lt_mem_nhds zero_lt_one] with t ht
      rw [one_smul, normalize_smul_of_pos ht]
    simpa using hd.hasFDerivAt.apply_self_eq_smul_of_eventuallyEq (hasDerivAt_const 1 1) hhom
  · simp [fderiv_zero_of_not_differentiableAt hd]

/-- **The kernel of the derivative of the normalization.** Where the norm is differentiable, the
derivative of `v ↦ ‖v‖⁻¹ • v` at `x` kills exactly the multiples of `x`. -/
theorem ker_fderiv_normalize {x : E} (hd : DifferentiableAt ℝ (‖·‖) x) :
    LinearMap.ker (fderiv ℝ normalize x : E →ₗ[ℝ] E) = ℝ ∙ x := by
  refine le_antisymm (fun h hh ↦ ?_) ?_
  · rcases eq_or_ne x 0 with rfl | hx
    · -- The norm is differentiable at the origin only on the zero space.
      rcases subsingleton_or_nontrivial E with hE | hE
      · simp [Subsingleton.elim h 0]
      · exact absurd hd (not_differentiableAt_norm_zero E)
    have hh0 : fderiv ℝ normalize x h = 0 := LinearMap.mem_ker.mp hh
    have hN : DifferentiableAt ℝ (normalize : E → E) x :=
      (hd.inv (norm_ne_zero_iff.mpr hx)).smul differentiableAt_id
    -- Differentiating `v = ‖v‖ • normalize v` at `x`.
    have hprod : HasFDerivAt (fun v : E ↦ ‖v‖ • normalize v) _ x :=
      hd.hasFDerivAt.smul hN.hasFDerivAt
    rw [show (fun v : E ↦ ‖v‖ • normalize v) = id from funext norm_smul_normalize] at hprod
    have h1 := congrArg (fun L : E →L[ℝ] E ↦ L h) (hprod.unique (hasFDerivAt_id x))
    simp only [add_apply, smul_apply, hh0, smul_zero,
      ContinuousLinearMap.smulRight_apply, zero_add, ContinuousLinearMap.id_apply] at h1
    refine Submodule.mem_span_singleton.mpr ⟨fderiv ℝ (fun v : E ↦ ‖v‖) x h * ‖x‖⁻¹, ?_⟩
    rwa [mul_smul, ← NormedSpace.normalize]
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    exact fderiv_normalize_apply_self x

/-- **The derivative of the normalization is injective along an affine subspace missing the
origin.** At a point `x` of an affine subspace not containing the origin, where the norm is
differentiable, the derivative of the normalization kills no nonzero direction of the subspace. -/
theorem eq_zero_of_fderiv_normalize_apply_eq_zero {s : AffineSubspace ℝ E} (hs : (0 : E) ∉ s)
    {x h : E} (hx : x ∈ s) (hd : DifferentiableAt ℝ (‖·‖) x) (hh : h ∈ s.direction)
    (hN : fderiv ℝ normalize x h = 0) : h = 0 := by
  -- A direction killed by the derivative is a multiple of `x`, but `x` is not a direction of the
  -- subspace, since otherwise the origin would lie on it.
  have hxs : x ∉ s.direction := fun hxd ↦ hs <|
    (AffineSubspace.vsub_left_mem_direction_iff_mem hx 0).mp
      (by simpa using s.direction.neg_mem hxd)
  exact Submodule.disjoint_def.mp (Submodule.disjoint_span_singleton_of_notMem hxs) h hh
    ((ker_fderiv_normalize hd).le (LinearMap.mem_ker.mpr hN))

/-- The derivative of the normalization `x ↦ ‖x‖⁻¹ • x` at `x` has norm at most `2 / ‖x‖`. At
`x = 0` both sides are zero. -/
theorem norm_fderiv_normalize_le (x : E) : ‖fderiv ℝ (normalize : E → E) x‖ ≤ 2 / ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  refine norm_fderiv_le_of_lip' ℝ (by positivity) ?_
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  have h := norm_mul_dist_sphereDirection_le
    ⟨normalize x, mem_sphere_zero_iff_norm.2 (norm_normalize hx)⟩ y x
  rw [Subtype.dist_eq, dist_eq_norm, coe_sphereDirection_of_ne_zero _ hy,
    coe_sphereDirection_of_ne_zero _ hx] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (norm_pos_iff.2 hx), mul_comm]
  exact h

end NormedSpace
