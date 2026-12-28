/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Oscillator

/-!
# Dilated Hermite functions

For a scale `c` the dilated Hermite function `x ↦ √c ψₖ(c x)` is the image of the Hermite
function `ψₖ` (`TauCeti.hermiteFunction`) under the dilation by `c`, normalized so that for
`0 < c` the dilation is unitary on `L²(ℝ)`. The dilated functions are therefore again orthonormal.

## Main definitions

* `TauCeti.dilatedHermiteFunction c k`: the function `x ↦ √c ψₖ(c x)`.

## Main results

* `TauCeti.hasDerivAt_dilatedHermiteFunction` (and its `deriv` form
  `TauCeti.deriv_dilatedHermiteFunction`): the derivative ladder relation.
* `TauCeti.hasDerivAt_deriv_dilatedHermiteFunction`: the Hermite equation at the scale `c`.
* `TauCeti.memLp_two_dilatedHermiteFunction`: the dilated Hermite functions are square
  integrable.
* `TauCeti.integral_dilatedHermiteFunction_mul_dilatedHermiteFunction`: for `0 < c` the dilated
  Hermite functions are orthonormal in `L²(ℝ)`.
-/

public section

namespace TauCeti

open MeasureTheory Real

/-- The `k`th Hermite function **dilated by the scale `c`**, `x ↦ √c ψₖ(c x)`. The outer factor
makes the dilation unitary on `L²(ℝ)` when `0 < c`. -/
noncomputable def dilatedHermiteFunction (c : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  √c * hermiteFunction k (c * x)

/-- Defining formula for `TauCeti.dilatedHermiteFunction`. -/
theorem dilatedHermiteFunction_def (c : ℝ) (k : ℕ) (x : ℝ) :
    dilatedHermiteFunction c k x = √c * hermiteFunction k (c * x) := (rfl)

/-- The dilated Hermite functions are continuous. -/
@[fun_prop]
theorem continuous_dilatedHermiteFunction (c : ℝ) (k : ℕ) :
    Continuous (dilatedHermiteFunction c k) :=
  continuous_const.mul ((continuous_hermiteFunction k).comp (continuous_const.mul continuous_id))

/-- The dilated Hermite functions are square integrable. -/
theorem memLp_two_dilatedHermiteFunction (c : ℝ) (k : ℕ) :
    MemLp (dilatedHermiteFunction c k) 2 volume := by
  rcases eq_or_ne c 0 with rfl | hc
  · have h0 : dilatedHermiteFunction 0 k = 0 := funext fun x ↦ by
      simp [dilatedHermiteFunction_def]
    rw [h0]
    exact MemLp.zero
  refine (memLp_two_iff_integrable_sq
    (continuous_dilatedHermiteFunction c k).aestronglyMeasurable).2 ?_
  refine (((memLp_two_hermiteFunction k).integrable_sq.comp_mul_left' hc).const_mul
    (√c ^ 2)).congr (.of_forall fun x ↦ ?_)
  simp [dilatedHermiteFunction_def, mul_pow]

/-- The dilated Hermite functions are integrable. -/
theorem integrable_dilatedHermiteFunction (c : ℝ) (k : ℕ) :
    Integrable (dilatedHermiteFunction c k) := by
  rcases eq_or_ne c 0 with rfl | hc
  · refine (integrable_zero ℝ ℝ volume).congr (.of_forall fun x ↦ ?_)
    simp [dilatedHermiteFunction_def]
  · exact ((integrable_hermiteFunction k).comp_mul_left' hc).const_mul _

/-- The dilated Hermite function `φₖ` has the parity of `k`: `φₖ(-x) = (-1)ᵏ φₖ(x)`. -/
@[simp]
theorem dilatedHermiteFunction_neg (c : ℝ) (k : ℕ) (x : ℝ) :
    dilatedHermiteFunction c k (-x) = (-1) ^ k * dilatedHermiteFunction c k x := by
  rw [dilatedHermiteFunction_def, dilatedHermiteFunction_def, mul_neg, hermiteFunction_neg]
  ring

/-- **Derivative ladder relation** of the dilated Hermite functions `φₖ`:
`φₖ' = c √(k / 2) φₖ₋₁ - c √((k + 1) / 2) φₖ₊₁`. -/
theorem hasDerivAt_dilatedHermiteFunction (c : ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt (dilatedHermiteFunction c k)
      (c * √(k / 2) * dilatedHermiteFunction c (k - 1) x -
        c * √((k + 1) / 2) * dilatedHermiteFunction c (k + 1) x) x := by
  have h := (((hasDerivAt_hermiteFunction k (c * x)).comp x
    ((hasDerivAt_id x).const_mul c)).const_mul √c)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun y ↦ dilatedHermiteFunction_def c k y)
  rw [dilatedHermiteFunction_def, dilatedHermiteFunction_def]
  ring

/-- The `deriv` form of `TauCeti.hasDerivAt_dilatedHermiteFunction`. -/
@[simp, grind =]
theorem deriv_dilatedHermiteFunction (c : ℝ) (k : ℕ) (x : ℝ) :
    deriv (dilatedHermiteFunction c k) x =
      c * √(k / 2) * dilatedHermiteFunction c (k - 1) x -
        c * √((k + 1) / 2) * dilatedHermiteFunction c (k + 1) x :=
  (hasDerivAt_dilatedHermiteFunction c k x).deriv

/-- **The Hermite equation of the dilated Hermite functions**:
`φₖ''(x) = c² ((c x)² - (2k + 1)) φₖ(x)`. -/
theorem hasDerivAt_deriv_dilatedHermiteFunction (c : ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt (deriv (dilatedHermiteFunction c k))
      (c ^ 2 * ((c * x) ^ 2 - (2 * k + 1)) * dilatedHermiteFunction c k x) x := by
  have hd : deriv (dilatedHermiteFunction c k) =
      fun y ↦ √c * (c * deriv (hermiteFunction k) (c * y)) := funext fun y ↦ by
    have h := deriv_const_mul_field (x := y) (v := fun y ↦ hermiteFunction k (c * y)) √c
    rwa [deriv_comp_mul_left, smul_eq_mul] at h
  rw [hd, dilatedHermiteFunction_def]
  refine ((((hasDerivAt_deriv_hermiteFunction k (c * x)).comp x
    ((hasDerivAt_id x).const_mul c)).const_mul c).const_mul √c).congr_deriv ?_
  ring

/-- The derivatives of the dilated Hermite functions are integrable. -/
theorem integrable_deriv_dilatedHermiteFunction (c : ℝ) (k : ℕ) :
    Integrable (deriv (dilatedHermiteFunction c k)) := by
  rw [funext (deriv_dilatedHermiteFunction c k)]
  exact ((integrable_dilatedHermiteFunction c _).const_mul _).sub
    ((integrable_dilatedHermiteFunction c _).const_mul _)

/-- The derivatives of the dilated Hermite functions are continuous. -/
theorem continuous_deriv_dilatedHermiteFunction (c : ℝ) (k : ℕ) :
    Continuous (deriv (dilatedHermiteFunction c k)) := by
  rw [funext (deriv_dilatedHermiteFunction c k)]
  fun_prop

/-- **Orthonormality** of the dilated Hermite functions: for `0 < c`,
`∫ x, √c ψᵢ(c x) · √c ψⱼ(c x) = if i = j then 1 else 0`. -/
theorem integral_dilatedHermiteFunction_mul_dilatedHermiteFunction {c : ℝ} (hc : 0 < c)
    (i j : ℕ) :
    ∫ x, dilatedHermiteFunction c i x * dilatedHermiteFunction c j x =
      if i = j then 1 else 0 := by
  have h := Measure.integral_comp_mul_left
    (fun y ↦ hermiteFunction i y * hermiteFunction j y) c
  simp only [dilatedHermiteFunction_def, mul_mul_mul_comm (√c), mul_self_sqrt hc.le]
  rw [integral_const_mul, h, integral_hermiteFunction_mul_hermiteFunction, abs_inv,
    abs_of_pos hc, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

end TauCeti
