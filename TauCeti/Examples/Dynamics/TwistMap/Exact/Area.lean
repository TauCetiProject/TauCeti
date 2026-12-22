/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.TwistMap.Exact.Area
public import TauCeti.Examples.Dynamics.TwistMap.Exact.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.LinearAlgebra.Determinant.Prod

/-!
# Exact maps preserve area: checks

Checks for `TauCeti.IsExactForPrimitive.fderiv_apply_zero_one_mul_det`, for the primitive `λ = y dx`
(`ρ = ∂_y y = 1`):

* the standard map `(x, y) ↦ (x + y + ε sin 2πx, y + ε sin 2πx)`, exact by
  `TauCeti.Examples.ExactTwistMap.isExactForPrimitive_standardMap`, has Jacobian determinant `1`
  at every point;
* the shifted shear `(x, y) ↦ (x + y, y + c)` also has Jacobian determinant `1` for every `c`,
  but is exact only for `c = 0`: area preservation does not imply exactness, and the converse
  direction proved here is the only one.
-/

public section

noncomputable section

open Set Real TauCeti.Examples.ExactTwistMap

namespace TauCeti.Examples.TwistMapExactArea

/-- The second coordinate `y` has partial derivative `1` in `y`. -/
theorem fderiv_snd_zero_one (p : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => q.2) p (0, 1) = 1 := by
  rw [fderiv_snd, ContinuousLinearMap.coe_snd']

/-- The standard map has Jacobian determinant `1`, because it is exact for `y dx`. -/
theorem det_fderiv_standardMap (ε : ℝ) (p : ℝ × ℝ) : (fderiv ℝ (standardMap ε) p).det = 1 := by
  have hC : ContDiff ℝ 1 (standardMap ε) := by
    rw [coe_standardMap]
    fun_prop
  have h := (isExactForPrimitive_standardMap ε).fderiv_apply_zero_one_mul_det isOpen_univ
    (p := p) ⟨mem_univ _, mem_univ _⟩ hC.contDiffAt differentiableAt_snd differentiableAt_snd
  rwa [fderiv_snd_zero_one, fderiv_snd_zero_one, one_mul] at h

/-- The shifted shear has Jacobian determinant `1` for every shift `c`, though it is exact only
for `c = 0`. -/
example (c : ℝ) (p : ℝ × ℝ) : (fderiv ℝ (shiftedShear c) p).det = 1 := by
  rw [(hasFDerivAt_shiftedShear c p).fderiv, ContinuousLinearMap.det, LinearMap.det_finTwoProd]
  simp

end TauCeti.Examples.TwistMapExactArea
