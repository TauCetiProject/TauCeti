/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Sturm.PruferAngle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The Prüfer angle of the sine

For the equation `-u'' = u`, that is `p = r = 1`, `q = 0` and `λ = 1`, the solution `u = sin` has
quasi-derivative `cos`, and `θ(x) = x` is a Prüfer angle of `(sin, cos)`. The zero count
`TauCeti.SLCoeffs.IsSolution.ncard_setOf_eq_zero_eq_ceil_sub_floor` then says that the sine has
`⌈b / π⌉ - ⌊a / π⌋ - 1` zeros in `(a, b)`. The special cases `(0, 2π)` and `(0, π)` show that zeros
at the ends of the interval are not counted.
-/

public section

open Set
open scoped Real

namespace TauCeti.PruferAngleExample

variable {a b : ℝ}

/-- The coefficients `p = r = 1` and `q = 0` on `[a, b]`. -/
@[expose, simps] def unitCoeffs (hab : a < b) : SLCoeffs a b where
  p := 1
  q := 0
  r := 1
  lt := hab
  continuousOn_p := continuousOn_const
  continuousOn_q := continuousOn_const
  continuousOn_r := continuousOn_const
  pos_p _ _ := one_pos
  pos_r _ _ := one_pos

/-- The sine solves `-u'' = u`, with quasi-derivative the cosine. -/
theorem isSolution_sin_cos (hab : a < b) :
    (unitCoeffs hab).IsSolution 1 0 Real.sin Real.cos :=
  SLCoeffs.isSolution_iff.2 fun x _ ↦ ⟨by simpa using (Real.hasDerivAt_sin x).hasDerivWithinAt,
    by simpa using (Real.hasDerivAt_cos x).hasDerivWithinAt⟩

/-- The identity is a Prüfer angle of `(sin, cos)`. -/
theorem isPruferAngle_sin_cos : IsPruferAngle a b Real.sin Real.cos id :=
  isPruferAngle_iff.2 ⟨continuousOn_id, by simp⟩

/-- The sine has `⌈b / π⌉ - ⌊a / π⌋ - 1` zeros in `(a, b)`. -/
theorem ncard_setOf_sin_eq_zero (hab : a < b) :
    ({x | x ∈ Ioo a b ∧ Real.sin x = 0}.ncard : ℤ) = ⌈b / π⌉ - ⌊a / π⌋ - 1 := by
  refine (isSolution_sin_cos hab).ncard_setOf_eq_zero_eq_ceil_sub_floor
    ⟨a, left_mem_Icc.2 hab.le, ?_⟩ isPruferAngle_sin_cos
  by_contra! h
  simpa [h.1, h.2] using Real.sin_sq_add_cos_sq a

/-- The sine has one zero in `(0, 2π)`, the point `π`. -/
example : {x | x ∈ Ioo 0 (2 * π) ∧ Real.sin x = 0}.ncard = 1 := by
  have h := ncard_setOf_sin_eq_zero Real.two_pi_pos
  rw [mul_div_cancel_right₀ _ Real.pi_ne_zero, zero_div, Int.floor_zero, Int.ceil_ofNat] at h
  lia

/-- The sine has no zero in `(0, π)`. -/
example : {x | x ∈ Ioo 0 π ∧ Real.sin x = 0}.ncard = 0 := by
  have h := ncard_setOf_sin_eq_zero Real.pi_pos
  rw [div_self Real.pi_ne_zero, zero_div, Int.floor_zero, Int.ceil_one] at h
  lia

end TauCeti.PruferAngleExample
