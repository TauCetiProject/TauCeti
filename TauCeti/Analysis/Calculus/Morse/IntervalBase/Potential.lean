/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.OneDimensional
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The double-well potential of the interval base

A continuation between two Morse functions `f₀` and `f₁` on `X` can be realized as a Morse
function on the product `X × ℝ`, of the form `F(x, t) = C h(t) + f_t(x)` with the double-well
`h(t) = (t² - 1)² / 4` and a large constant `C > 0`. This file studies its base factor, the
function `C h` of the parameter `t` alone (`TauCeti.intervalBasePotential`).

For `C > 0`, the source `0` has Hessian `-C` and Morse index one. The sinks `-1` and `1` have
Hessian `2 C` and Morse index zero.

## Main declarations

* `TauCeti.intervalBasePotential`: the function `C (t² - 1)² / 4`.
* `TauCeti.isNondegenerateCriticalPoint_intervalBasePotential_zero`,
  `TauCeti.morseIndex_intervalBasePotential_zero` and their analogues at `1`: the endpoint critical
  points and their Morse indices.
* `TauCeti.isNondegenerateCriticalPoint_intervalBasePotential_iff` and
  `TauCeti.morseIndex_intervalBasePotential_neg_one`: the critical points are `-1`, `0` and `1`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4 (continuation maps).
-/

public section

open scoped Gradient

namespace TauCeti

variable {C : ℝ}

/-- The base potential `C h(t)` of a continuation, with `h(t) = (t² - 1)² / 4`. Its negative
gradient is `C t (1 - t²)`. -/
noncomputable def intervalBasePotential (C : ℝ) (t : ℝ) : ℝ :=
  C * ((t ^ 2 - 1) ^ 2 / 4)

theorem intervalBasePotential_apply (C t : ℝ) :
    intervalBasePotential C t = C * ((t ^ 2 - 1) ^ 2 / 4) := (rfl)

/-- At rate zero the interval-base potential is the zero function. -/
@[simp]
theorem intervalBasePotential_zero_left : intervalBasePotential 0 = 0 := by
  funext t
  simp [intervalBasePotential]

/-- The base potential is a polynomial, hence smooth. -/
theorem contDiff_intervalBasePotential (C : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (intervalBasePotential C) := by
  unfold intervalBasePotential
  fun_prop

/-- The derivative of the base potential is `C t (t² - 1)`. -/
theorem hasDerivAt_intervalBasePotential (C t : ℝ) :
    HasDerivAt (intervalBasePotential C) (C * t * (t ^ 2 - 1)) t := by
  refine (((((hasDerivAt_pow 2 t).sub_const 1).pow 2).div_const 4).const_mul C).congr_deriv ?_
  norm_num
  ring

@[simp]
theorem deriv_intervalBasePotential (C : ℝ) :
    deriv (intervalBasePotential C) = fun t ↦ C * t * (t ^ 2 - 1) :=
  funext fun t ↦ (hasDerivAt_intervalBasePotential C t).deriv

/-- The gradient of the base potential is `C t (t² - 1)`, so its negative gradient is the field
`C t (1 - t²)`. -/
@[simp]
theorem gradient_intervalBasePotential (C t : ℝ) :
    ∇ (intervalBasePotential C) t = C * t * (t ^ 2 - 1) := by
  rw [gradient_eq_deriv', deriv_intervalBasePotential]

/-- The second derivative of the base potential is `C (3 t² - 1)`: it is `-C` at `0` and `2 C` at
`1`. -/
@[simp]
theorem iteratedDeriv_two_intervalBasePotential (C t : ℝ) :
    iteratedDeriv 2 (intervalBasePotential C) t = C * (3 * t ^ 2 - 1) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_intervalBasePotential]
  refine (((hasDerivAt_id t).const_mul C).mul ((hasDerivAt_pow 2 t).sub_const 1)).congr_deriv
    ?_ |>.deriv
  simp only [id, Nat.cast_ofNat]
  ring

/-- The Hessian operator of the base potential at `t` is multiplication by `C (3 t² - 1)`. -/
@[simp]
theorem hessianOperator_intervalBasePotential (C t : ℝ) :
    hessianOperator (intervalBasePotential C) t =
      (C * (3 * t ^ 2 - 1)) • ContinuousLinearMap.id ℝ ℝ := by
  rw [hessianOperator_real, iteratedDeriv_two_intervalBasePotential]

/-! ### The critical points -/

/-- For `C ≠ 0`, `0` is a nondegenerate critical point of the base potential, with Hessian `-C`. -/
theorem isNondegenerateCriticalPoint_intervalBasePotential_zero (hC : C ≠ 0) :
    IsNondegenerateCriticalPoint (intervalBasePotential C) 0 := by
  rw [isNondegenerateCriticalPoint_real_iff (contDiff_intervalBasePotential C).contDiffAt,
    iteratedDeriv_two_intervalBasePotential, deriv_intervalBasePotential]
  simpa using hC

/-- For `C ≠ 0`, `1` is a nondegenerate critical point of the base potential, with Hessian `2 C`.
-/
theorem isNondegenerateCriticalPoint_intervalBasePotential_one (hC : C ≠ 0) :
    IsNondegenerateCriticalPoint (intervalBasePotential C) 1 := by
  rw [isNondegenerateCriticalPoint_real_iff (contDiff_intervalBasePotential C).contDiffAt,
    iteratedDeriv_two_intervalBasePotential, deriv_intervalBasePotential]
  norm_num [hC]

/-- For `C > 0` the critical point `0` of the base potential is a local maximum: its Morse index
is `1`. -/
@[simp]
theorem morseIndex_intervalBasePotential_zero (hC : 0 < C) :
    morseIndex (intervalBasePotential C) 0 = 1 :=
  morseIndex_real_of_neg
    (by rw [iteratedDeriv_two_intervalBasePotential]; linarith)

/-- For `0 ≤ C` the Morse index at `1` is zero. At `C = 0` the potential is constant. -/
@[simp]
theorem morseIndex_intervalBasePotential_one (hC : 0 ≤ C) :
    morseIndex (intervalBasePotential C) 1 = 0 := by
  rcases hC.eq_or_lt with rfl | hC
  · rw [intervalBasePotential_zero_left, Pi.zero_def]
    exact morseIndex_const 0
  · apply morseIndex_real_of_pos
    rw [iteratedDeriv_two_intervalBasePotential]
    nlinarith

/-- **The base potential is a Morse function**: for `C ≠ 0` its critical points are `-1`, `0` and
`1`, all nondegenerate. -/
@[simp]
theorem isNondegenerateCriticalPoint_intervalBasePotential_iff (hC : C ≠ 0) {t : ℝ} :
    IsNondegenerateCriticalPoint (intervalBasePotential C) t ↔ t = -1 ∨ t = 0 ∨ t = 1 := by
  rw [isNondegenerateCriticalPoint_real_iff (contDiff_intervalBasePotential C).contDiffAt,
    iteratedDeriv_two_intervalBasePotential, deriv_intervalBasePotential]
  beta_reduce
  have hfac : C * t * (t ^ 2 - 1) = C * (t * (t + 1) * (t - 1)) := by ring
  rw [hfac]
  simp only [mul_eq_zero, hC, false_or, add_eq_zero_iff_eq_neg, sub_eq_zero]
  refine ⟨fun h ↦ by tauto, fun h ↦ ⟨by tauto, ?_⟩⟩
  rcases h with rfl | rfl | rfl <;> norm_num [hC]

/-- For `0 ≤ C` the Morse index at `-1` is zero. At `C = 0` the potential is constant. -/
@[simp]
theorem morseIndex_intervalBasePotential_neg_one (hC : 0 ≤ C) :
    morseIndex (intervalBasePotential C) (-1) = 0 := by
  have hQ : hessianQuadraticForm (intervalBasePotential C) (-1) =
      hessianQuadraticForm (intervalBasePotential C) 1 := by
    refine QuadraticMap.ext fun v ↦ ?_
    simp only [hessianQuadraticForm_real_apply, iteratedDeriv_two_intervalBasePotential]
    norm_num
  simpa only [morseIndex_def, hQ] using morseIndex_intervalBasePotential_one hC

end TauCeti

end
