/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The normalization map on an inner product space

On a real inner product space the norm is smooth away from the origin, and so is the
normalization `NormedSpace.normalize x = ‖x‖⁻¹ • x`, which sends a nonzero vector to the unit
vector in its direction. Composing a smooth function on the unit sphere with it gives the functions
that are positively homogeneous of degree zero, such as the angular cutoffs of microlocal analysis.
For `x ≠ 0`, the normalization `normalize x` is also the unique nearest point of the unit sphere
to `x`.

## Main results

* `NormedSpace.contDiffAt_normalize`: `normalize` is smooth at every nonzero vector.
* `NormedSpace.contDiffOn_normalize`: `normalize` is smooth on the complement of the origin.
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
