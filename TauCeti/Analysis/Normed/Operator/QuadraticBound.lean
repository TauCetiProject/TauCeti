/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic

import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Affine functions below the squared norm

On a real seminormed space the convex conjugate of `‖·‖ ^ 2` is `D ↦ ‖D‖ ^ 2 / 4`, where `‖D‖` is
the operator norm. Equivalently, the affine function `w ↦ a + D w` lies below `‖·‖ ^ 2` exactly when
`a ≤ -‖D‖ ^ 2 / 4` (`ContinuousLinearMap.forall_add_apply_le_norm_sq_iff`). For a subsolution of a
Hamilton–Jacobi equation this converts increments along all velocities into a bound on the gradient.
-/

public section

namespace ContinuousLinearMap

/-- An affine function `w ↦ a + D w` with continuous linear part `D` lies below `‖·‖ ^ 2` if and
only if `a + ‖D‖ ^ 2 / 4 ≤ 0`: the convex conjugate of `‖·‖ ^ 2` is `‖·‖ ^ 2 / 4`. -/
theorem forall_add_apply_le_norm_sq_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {D : E →L[ℝ] ℝ} {a : ℝ} : (∀ w, a + D w ≤ ‖w‖ ^ 2) ↔ a + ‖D‖ ^ 2 / 4 ≤ 0 := by
  refine ⟨fun h ↦ ?_, fun h w ↦ ?_⟩
  · have ha : a ≤ 0 := by simpa using h 0
    have hD : ‖D‖ ≤ 2 * √(-a) := by
      refine D.opNorm_le_bound (by positivity) fun w ↦ ?_
      have hdisc := discrim_le_zero (a := ‖w‖ ^ 2) (b := -D w) (c := -a) fun r ↦ by
        have := h (r • w)
        rw [map_smul, smul_eq_mul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at this
        linarith
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, mul_pow, Real.sq_sqrt (neg_nonneg.2 ha)]
      rw [discrim] at hdisc
      linarith
    have hsq := pow_le_pow_left₀ (norm_nonneg D) hD 2
    rw [mul_pow, Real.sq_sqrt (neg_nonneg.2 ha)] at hsq
    linarith
  · have hDw : D w ≤ ‖D‖ * ‖w‖ := (Real.le_norm_self _).trans (D.le_opNorm w)
    linarith [sq_nonneg (‖D‖ / 2 - ‖w‖)]

end ContinuousLinearMap
