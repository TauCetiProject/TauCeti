/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The variable `ζ = (2/3) x^{3/2}` of the Airy functions

The asymptotic expansions of the Airy functions on the positive real axis are written in the
variable `ζ = (2/3) x^{3/2}` (DLMF 9.7.1). This file defines it as a function of a real `x` and
records its basic properties.

## Main results

* `Real.airyZeta`: the variable `ζ = (2/3) x^{3/2}`.
* `Real.airyZeta_nonneg`, `Real.airyZeta_pos`: `ζ ≥ 0` at every real `x`, and `ζ > 0` for `x > 0`.
* `Real.hasDerivAt_airyZeta`, `Real.differentiable_airyZeta`, `Real.continuous_airyZeta`:
  `ζ′ = √x`, so `ζ` is differentiable and continuous.
* `Real.tendsto_airyZeta_atTop`: `ζ → ∞` as `x → ∞`.

## References

* NIST Digital Library of Mathematical Functions, §9.7, <https://dlmf.nist.gov/9.7>.
-/

public section

noncomputable section

open Filter
open scoped Real

namespace TauCeti

/-- `ζ = (2/3) x^{3/2}`, the variable of the asymptotic expansions of the Airy functions on the
positive real axis (DLMF 9.7.1). -/
def _root_.Real.airyZeta (x : ℝ) : ℝ := 2 / 3 * x ^ (3 / 2 : ℝ)

/-- The defining expression of `ζ`. -/
theorem _root_.Real.airyZeta_def (x : ℝ) : Real.airyZeta x = 2 / 3 * x ^ (3 / 2 : ℝ) := (rfl)

/-- `ζ(0) = 0`. -/
@[simp]
theorem _root_.Real.airyZeta_zero : Real.airyZeta 0 = 0 := by
  simp [Real.airyZeta_def]

/-- `ζ ≥ 0` at every real `x`; for `x < 0` the real power `x^{3/2}` is `0`. -/
theorem _root_.Real.airyZeta_nonneg (x : ℝ) : 0 ≤ Real.airyZeta x := by
  rw [Real.airyZeta_def]
  rcases le_or_gt 0 x with hx | hx
  · positivity
  · rw [Real.rpow_def_of_neg hx, show (3 / 2 : ℝ) * π = π / 2 + π by ring, Real.cos_add_pi,
      Real.cos_pi_div_two, neg_zero, mul_zero, mul_zero]

/-- `ζ > 0` for `x > 0`. -/
theorem _root_.Real.airyZeta_pos {x : ℝ} (hx : 0 < x) : 0 < Real.airyZeta x := by
  rw [Real.airyZeta_def]
  positivity

/-- `ζ′ = √x` at every real `x`; for `x < 0` both sides are `0`. -/
theorem _root_.Real.hasDerivAt_airyZeta (x : ℝ) : HasDerivAt Real.airyZeta (√x) x := by
  have h := (Real.hasDerivAt_rpow_const (x := x) (p := 3 / 2) (Or.inr (by norm_num))).const_mul
    (2 / 3 : ℝ)
  have hx : x ^ (1 / 2 : ℝ) = √x := by
    rcases le_or_gt 0 x with _ | hx
    · rw [Real.sqrt_eq_rpow]
    · rw [Real.rpow_def_of_neg hx, Real.sqrt_eq_zero_of_nonpos hx.le,
        show (1 / 2 : ℝ) * π = π / 2 by ring, Real.cos_pi_div_two, mul_zero]
  refine h.congr_deriv ?_
  rw [← hx, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
  ring

/-- `ζ` is differentiable. -/
@[fun_prop]
theorem _root_.Real.differentiable_airyZeta : Differentiable ℝ Real.airyZeta := fun x =>
  (Real.hasDerivAt_airyZeta x).differentiableAt

/-- `ζ` is continuous. -/
@[fun_prop]
theorem _root_.Real.continuous_airyZeta : Continuous Real.airyZeta :=
  Real.differentiable_airyZeta.continuous

/-- `ζ → ∞` as `x → ∞`. -/
theorem _root_.Real.tendsto_airyZeta_atTop : Tendsto Real.airyZeta atTop atTop :=
  (tendsto_rpow_atTop (by norm_num)).const_mul_atTop (by norm_num)

end TauCeti
