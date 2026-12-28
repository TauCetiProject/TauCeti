/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Normed.Module.Normalize.FDeriv

/-!
# The normalization map on an inner product space

On a real inner product space the norm is smooth away from the origin, and so is the
normalization `NormedSpace.normalize x = ‖x‖⁻¹ • x`, which sends a nonzero vector to the unit
vector in its direction. Composing a smooth function on the unit sphere with it gives the functions
that are positively homogeneous of degree zero, such as the angular cutoffs of microlocal analysis.
For `x ≠ 0`, the normalization `normalize x` is also the unique nearest point of the unit sphere
to `x`. Since `normalize` is constant along the ray through `x ≠ 0`, the kernel of its derivative
at `x` is the line `ℝ ∙ x`; so the derivative is injective along any affine subspace through `x`
that misses the origin.

## Main results

* `NormedSpace.contDiffAt_normalize`: `normalize` is smooth at every nonzero vector.
* `NormedSpace.contDiffOn_normalize`: `normalize` is smooth on the complement of the origin.
* `NormedSpace.ker_fderiv_normalize`: for `x ≠ 0`, the kernel of the derivative of `normalize`
  at `x` is the line `ℝ ∙ x`.
* `NormedSpace.eq_zero_of_fderiv_normalize_apply_eq_zero`: the derivative of `normalize` is
  injective along an affine subspace missing the origin.
* `NormedSpace.eq_normalize_of_norm_sub_le`: for `x ≠ 0`, `normalize x` is the unique nearest
  point of the unit sphere to `x`.
-/

public section

open scoped ContDiff InnerProductSpace

namespace NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : WithTop ℕ∞}

/-- The normalization `x ↦ ‖x‖⁻¹ • x` is smooth at every nonzero vector of a real inner product
space. -/
theorem contDiffAt_normalize {x : E} (hx : x ≠ 0) : ContDiffAt ℝ n normalize x :=
  ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.2 hx)).smul contDiffAt_id

/-- The normalization `x ↦ ‖x‖⁻¹ • x` is smooth on the complement of the origin of a real inner
product space. -/
theorem contDiffOn_normalize : ContDiffOn ℝ n (normalize : E → E) {x | x ≠ 0} :=
  fun _ hx ↦ (contDiffAt_normalize hx).contDiffWithinAt

/-- **The kernel of the derivative of the normalization.** At `x ≠ 0`, the derivative of
`v ↦ ‖v‖⁻¹ • v` kills exactly the multiples of `x`. -/
theorem ker_fderiv_normalize {x : E} (hx : x ≠ 0) :
    LinearMap.ker (fderiv ℝ normalize x : E →ₗ[ℝ] E) = ℝ ∙ x := by
  refine le_antisymm (fun h hh ↦ ?_) ?_
  · have hh0 : fderiv ℝ normalize x h = 0 := hh
    have hnorm : DifferentiableAt ℝ (fun v : E ↦ ‖v‖) x :=
      (contDiffAt_norm ℝ hx).differentiableAt one_ne_zero
    have hN := (contDiffAt_normalize (n := 1) hx).differentiableAt one_ne_zero
    -- Differentiating `v = ‖v‖ • normalize v` at `x`.
    have hprod : HasFDerivAt (fun v : E ↦ ‖v‖ • normalize v) _ x :=
      hnorm.hasFDerivAt.smul hN.hasFDerivAt
    rw [show (fun v : E ↦ ‖v‖ • normalize v) = id from funext norm_smul_normalize] at hprod
    have h1 := congrArg (fun L : E →L[ℝ] E ↦ L h) (hprod.unique (hasFDerivAt_id x))
    simp only [add_apply, smul_apply, hh0, smul_zero, ContinuousLinearMap.smulRight_apply,
      zero_add, ContinuousLinearMap.id_apply] at h1
    refine Submodule.mem_span_singleton.mpr ⟨fderiv ℝ (fun v : E ↦ ‖v‖) x h * ‖x‖⁻¹, ?_⟩
    rw [mul_smul]
    exact h1
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    exact fderiv_normalize_apply_self x

/-- **The derivative of the normalization is injective along an affine subspace missing the
origin.** A direction of the subspace killed by the derivative at `x` would be a multiple of `x`,
so `x` would be a direction and the origin would lie on the subspace. -/
theorem eq_zero_of_fderiv_normalize_apply_eq_zero {s : AffineSubspace ℝ E} (hs : (0 : E) ∉ s)
    {x h : E} (hx : x ∈ s) (hh : h ∈ s.direction) (hN : fderiv ℝ normalize x h = 0) : h = 0 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hs hx
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp
    ((ker_fderiv_normalize hx0).le (LinearMap.mem_ker.mpr hN))
  by_contra ht
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact ht (zero_smul ℝ x)
  refine hs ?_
  have hdir : -x ∈ s.direction := by
    have := s.direction.smul_mem (-t⁻¹) hh
    rwa [smul_smul, neg_mul, inv_mul_cancel₀ ht0, neg_one_smul] at this
  simpa using AffineSubspace.vadd_mem_of_mem_direction hdir hx

/-- **For `x ≠ 0`, `normalize x` is the unique nearest point of the unit sphere to `x`.** A unit
vector `y` with `‖x - y‖ ≤ ‖x - normalize x‖` equals `normalize x`. -/
theorem eq_normalize_of_norm_sub_le {x y : E} (hy : ‖y‖ = 1)
    (h : ‖x - y‖ ≤ ‖x - normalize x‖) : y = normalize x := by
  rcases eq_or_ne x 0 with rfl | hx
  · norm_num [hy] at h
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hxu : ⟪x, normalize x⟫_ℝ = ‖x‖ := by
    rw [normalize, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  -- Expanding the squares gives `⟪x, y⟫ ≥ ⟪x, normalize x⟫ = ‖x‖ = ‖x‖ ‖y‖`, the equality case
  -- of Cauchy–Schwarz.
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_normalize_eq_one_iff.2 hx, hy, hxu] at h2
  have hin : ⟪x, y⟫_ℝ = ‖x‖ * ‖y‖ := by
    rw [hy, mul_one]
    exact le_antisymm (by simpa [hy] using real_inner_le_norm x y) (by linarith)
  have hxy := inner_eq_norm_mul_iff_real.1 hin
  rw [hy, one_smul] at hxy
  rw [normalize, eq_inv_smul_iff₀ hx'.ne', ← hxy]

end NormedSpace
