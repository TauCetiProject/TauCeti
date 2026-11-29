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
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Smoothness of the normalization map

On a real inner product space the norm is smooth away from the origin, and so is the
normalization `NormedSpace.normalize x = ‖x‖⁻¹ • x`, which sends a nonzero vector to the unit
vector in its direction. Composing a smooth function on the unit sphere with it gives the functions
that are positively homogeneous of degree zero, such as the angular cutoffs of microlocal analysis.

## Main results

* `NormedSpace.contDiffAt_normalize`: `normalize` is smooth at every nonzero vector.
* `NormedSpace.contDiffOn_normalize`: `normalize` is smooth on the complement of the origin.
* `NormedSpace.fderiv_normalize_apply_of_inner_eq_zero`: at a unit vector `z`, the derivative of
  `normalize` fixes every vector orthogonal to `z`.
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

/-- At a unit vector `z` of a real inner product space, the derivative of the normalization
`x ↦ ‖x‖⁻¹ • x` fixes every vector orthogonal to `z`: it is the orthogonal projection onto the
tangent space `zᗮ` of the unit sphere. -/
theorem fderiv_normalize_apply_of_inner_eq_zero {z w : E} (hz : ‖z‖ = 1) (hw : ⟪z, w⟫_ℝ = 0) :
    fderiv ℝ normalize z w = w := by
  -- `‖x‖⁻¹` is `(√s)⁻¹` at `s = ‖x‖ ^ 2`, whose derivative in direction `w` is a multiple of
  -- `⟪z, w⟫ = 0`.
  have hs : ‖z‖ ^ 2 ≠ 0 := by simp [hz]
  have hg := HasDerivAt.inv (Real.hasDerivAt_sqrt hs) (Real.sqrt_ne_zero'.mpr (by simp [hz]))
  have hinv := hg.comp_hasFDerivAt_of_eq z (hasStrictFDerivAt_norm_sq (F := E) z).hasFDerivAt rfl
  have hfun : ((fun s ↦ √s)⁻¹ ∘ fun x : E ↦ ‖x‖ ^ 2) = fun x ↦ ‖x‖⁻¹ :=
    funext fun x ↦ by simp [Real.sqrt_sq (norm_nonneg x)]
  rw [hfun] at hinv
  have hN : HasFDerivAt (𝕜 := ℝ) (fun x : E ↦ ‖x‖⁻¹ • x) _ z := hinv.smul (hasFDerivAt_id z)
  unfold normalize
  rw [hN.fderiv]
  simp [hz, hw]

end NormedSpace
