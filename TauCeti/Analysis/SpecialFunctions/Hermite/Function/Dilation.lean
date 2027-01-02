/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal
public import TauCeti.MeasureTheory.Function.Lp.Dilation
public import TauCeti.RingTheory.Polynomial.ThreeTermRecurrence
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Oscillator
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Dilated Hermite functions

For a scale `c` the dilated Hermite function `x ↦ √c ψₖ(c x)` is the image of the Hermite
function `ψₖ` (`TauCeti.hermiteFunction`) under the dilation by `c`, normalized so that for
`0 < c` the dilation is unitary on `L²(ℝ)`. The dilated functions are therefore again orthonormal.

## Main definitions

* `TauCeti.dilatedHermiteFunction c k`: the function `φₖ(x) = √c ψₖ(c x)`.
* `TauCeti.dilatedHermiteDerivMatrix c n`: the matrix of the derivative on `φ₀, …, φₙ₋₁`, whose
  column `k` consists of the coefficients of `φ'ₖ` in these functions.

## Main results

* `TauCeti.dilatedHermiteFunction_mul`: a dilation by `a ≥ 0` of a dilated Hermite function.
* `TauCeti.hasDerivAt_dilatedHermiteFunction` (and its `deriv` form
  `TauCeti.deriv_dilatedHermiteFunction`): the derivative ladder relation.
* `TauCeti.hasDerivAt_deriv_dilatedHermiteFunction`: the Hermite equation at the scale `c`.
* `TauCeti.sum_dilatedHermiteFunction_mul_dilatedHermiteDerivMatrix`: the combination of
  `φ₀, …, φₙ₋₁` with the coefficients in column `k` of the matrix of the derivative is `φ'ₖ`, with a
  correction by `φₙ` for `k = n - 1`.
* `TauCeti.integral_deriv_dilatedHermiteFunction`: `∫ φ'ₖ = 0`.
* `TauCeti.integral_deriv_dilatedHermiteFunction_mul_dilatedHermiteFunction_eq_zero`: `∫ φ'ᵢ φⱼ = 0`
  for `i` and `j` of the same parity.
* `TauCeti.mul_integral_dilatedHermiteFunction_pred`: the ladder relation of the integrals `∫ φₖ`.
* `TauCeti.memLp_two_dilatedHermiteFunction`: the dilated Hermite functions are square
  integrable.
* `TauCeti.integral_dilatedHermiteFunction_mul_dilatedHermiteFunction`: for `0 < c` the dilated
  Hermite functions are orthonormal in `L²(ℝ)`.
* `TauCeti.coeFn_dilateLp_hermiteFunctionLp`: for `0 < c` the dilated Hermite function represents
  the normalized dilation of the vector `ψₖ` of `L²(ℝ)` by `c⁻¹`.
-/

public section

namespace TauCeti

open MeasureTheory Matrix Real

/-- The `k`th Hermite function **dilated by the scale `c`**, `x ↦ √c ψₖ(c x)`. The outer factor
makes the dilation unitary on `L²(ℝ)` when `0 < c`. -/
noncomputable def dilatedHermiteFunction (c : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  √c * hermiteFunction k (c * x)

/-- Defining formula for `TauCeti.dilatedHermiteFunction`. -/
theorem dilatedHermiteFunction_def (c : ℝ) (k : ℕ) (x : ℝ) :
    dilatedHermiteFunction c k x = √c * hermiteFunction k (c * x) := (rfl)

/-- Dilating a dilated Hermite function by `a ≥ 0` multiplies its scale by `a`. -/
theorem dilatedHermiteFunction_mul {a : ℝ} (ha : 0 ≤ a) (c : ℝ) (k : ℕ) (x : ℝ) :
    dilatedHermiteFunction (a * c) k x = √a * dilatedHermiteFunction c k (a * x) := by
  rw [dilatedHermiteFunction_def, dilatedHermiteFunction_def, sqrt_mul ha, mul_assoc,
    mul_assoc a, mul_left_comm a]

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
  have hψ : ContDiff ℝ 2 fun y ↦ hermiteFunction k (c * y) :=
    ((contDiff_hermiteFunction k).comp (contDiff_const.mul contDiff_id)).of_le le_top
  rw [funext (dilatedHermiteFunction_def c k), deriv_const_mul_field']
  refine ((hψ.differentiable_deriv_two x).hasDerivAt.const_mul √c).congr_deriv ?_
  rw [deriv_deriv_hermiteFunction_comp_mul]
  ring

/-- The derivatives of the dilated Hermite functions are integrable. -/
theorem integrable_deriv_dilatedHermiteFunction (c : ℝ) (k : ℕ) :
    Integrable (deriv (dilatedHermiteFunction c k)) := by
  rw [funext (deriv_dilatedHermiteFunction c k)]
  exact ((integrable_dilatedHermiteFunction c _).const_mul _).sub
    ((integrable_dilatedHermiteFunction c _).const_mul _)

/-- The integral of the derivative of a dilated Hermite function vanishes. -/
theorem integral_deriv_dilatedHermiteFunction (c : ℝ) (k : ℕ) :
    ∫ x, deriv (dilatedHermiteFunction c k) x = 0 :=
  integral_eq_zero_of_hasDerivAt_of_integrable
    (fun x ↦ (hasDerivAt_dilatedHermiteFunction c k x).differentiableAt.hasDerivAt)
    (integrable_deriv_dilatedHermiteFunction c k) (integrable_dilatedHermiteFunction c k)

/-- The integrals `∫ φₖ` over the line satisfy the ladder relation of a constant curve. -/
theorem mul_integral_dilatedHermiteFunction_pred (c : ℝ) (k : ℕ) :
    c * √((k : ℝ) / 2) * ∫ x, dilatedHermiteFunction c (k - 1) x =
      c * √(((k + 1 : ℕ) : ℝ) / 2) * ∫ x, dilatedHermiteFunction c (k + 1) x := by
  have hi := integrable_dilatedHermiteFunction c
  have h := integral_deriv_dilatedHermiteFunction c k
  simp only [deriv_dilatedHermiteFunction] at h
  rw [integral_sub ((hi _).const_mul _) ((hi _).const_mul _), integral_const_mul,
    integral_const_mul, sub_eq_zero] at h
  exact_mod_cast h

/-- For `i` and `j` of the same parity, `∫ φ'ᵢ φⱼ = 0`: the integrand is odd. -/
theorem integral_deriv_dilatedHermiteFunction_mul_dilatedHermiteFunction_eq_zero (c : ℝ) {i j : ℕ}
    (h : Even (i + j)) :
    ∫ x, deriv (dilatedHermiteFunction c i) x * dilatedHermiteFunction c j x = 0 := by
  refine MeasureTheory.integral_eq_zero_of_odd (.of_forall fun x ↦ ?_)
  have hd := congrArg (fun f : ℝ → ℝ ↦ deriv f x) (funext (dilatedHermiteFunction_neg c i))
  simp only [deriv_comp_neg, deriv_const_mul_field'] at hd
  rw [← neg_eq_iff_eq_neg.2 hd.symm, dilatedHermiteFunction_neg]
  linear_combination -(deriv (dilatedHermiteFunction c i) x * dilatedHermiteFunction c j x) *
    ((pow_add (-1 : ℝ) i j).symm.trans h.neg_one_pow)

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

/-- For `0 < c` the normalized dilation `f ↦ (x ↦ √c f(c x))` of `L²(ℝ)`, which is
`MeasureTheory.Measure.dilateLp` at the scale `c⁻¹`, maps the Hermite function `ψₖ` to the class of
the dilated Hermite function `x ↦ √c ψₖ(c x)`. -/
theorem coeFn_dilateLp_hermiteFunctionLp {𝕜 : Type*} [RCLike 𝕜] {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Measure.dilateLp volume 𝕜 2 c⁻¹ (inv_pos.2 hc) (hermiteFunctionLp 𝕜 k) =ᵐ[volume]
      fun x ↦ algebraMap ℝ 𝕜 (dilatedHermiteFunction c k x) := by
  filter_upwards [Measure.coeFn_dilateLp_of_ae_eq (𝕜 := 𝕜) (inv_pos.2 hc)
    (coeFn_hermiteFunctionLp (𝕜 := 𝕜) k)] with x hx
  have hscale : c⁻¹ ^ (-((Module.finrank ℝ ℝ : ℝ) / (2 : ENNReal).toReal)) = √c := by
    rw [inv_rpow hc.le, rpow_neg hc.le, inv_inv, sqrt_eq_rpow]
    simp
  rw [hx, hscale, inv_inv, dilatedHermiteFunction_def, map_mul, Algebra.smul_def, smul_eq_mul]

/-! ### The matrix of the derivative -/

/-- The matrix of the derivative on the first `n` dilated Hermite functions: the entry `(j, k)` is
the coefficient of `φⱼ` in `φ'ₖ = c √(k / 2) φₖ₋₁ - c √((k + 1) / 2) φₖ₊₁`. It is the transpose of a
Jacobi matrix. For `0 < c` the entry is `∫ φⱼ φ'ₖ`. -/
noncomputable def dilatedHermiteDerivMatrix (c : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (jacobiMatrix (fun k ↦ -(c * √((k + 1) / 2))) 0 (fun k ↦ c * √(k / 2)) n)ᵀ

/-- The matrix of the derivative as the transpose of a Jacobi matrix. -/
theorem dilatedHermiteDerivMatrix_def (c : ℝ) (n : ℕ) : dilatedHermiteDerivMatrix c n =
    (jacobiMatrix (fun k ↦ -(c * √((k + 1) / 2))) 0 (fun k ↦ c * √(k / 2)) n)ᵀ := (rfl)

/-- The matrix of the derivative is linear in the scale. -/
theorem dilatedHermiteDerivMatrix_mul (a c : ℝ) (n : ℕ) :
    dilatedHermiteDerivMatrix (a * c) n = a • dilatedHermiteDerivMatrix c n := by
  simp only [dilatedHermiteDerivMatrix_def, ← transpose_smul, smul_jacobiMatrix, Pi.smul_def,
    Pi.zero_def, smul_eq_mul, mul_neg, mul_zero, mul_assoc]

/-- The combination of `φ₀, …, φₙ₋₁` with the coefficients in column `k` of the matrix of the
derivative is `φ'ₖ`, except for `k = n - 1`, where it is `φ'ₖ + c √(n / 2) φₙ`. -/
theorem sum_dilatedHermiteFunction_mul_dilatedHermiteDerivMatrix (c : ℝ) {n : ℕ} (k : Fin n)
    (x : ℝ) : ∑ j : Fin n, dilatedHermiteFunction c j x * dilatedHermiteDerivMatrix c n j k =
      deriv (dilatedHermiteFunction c k) x +
        (if (k : ℕ) + 1 = n then c * √(n / 2) else 0) * dilatedHermiteFunction c n x := by
  -- The row lemmas for Jacobi matrices take the vector extended by zero.
  set w : ℕ → ℝ := fun j ↦ if j < n then dilatedHermiteFunction c j x else 0 with hw
  have hwn : w n = 0 := by simp [hw]
  have hsum : ∑ j : Fin n, dilatedHermiteFunction c j x * dilatedHermiteDerivMatrix c n j k =
      ((fun j : Fin n ↦ w j) ᵥ* dilatedHermiteDerivMatrix c n) k := by
    simp [vecMul, dotProduct, hw]
  rw [hsum, dilatedHermiteDerivMatrix_def, vecMul_transpose, deriv_dilatedHermiteFunction]
  obtain ⟨_ | k, hk⟩ := k
  · rw [jacobiMatrix_mulVec_apply_zero _ _ _ hwn hk]
    rcases (show 1 < n ∨ 1 = n by omega) with h | rfl
    · simp [hw, h, h.ne]
    · simp [hw]
  · rw [jacobiMatrix_mulVec_apply_succ _ _ _ hwn hk]
    simp only [hw, show k < n by omega, Pi.zero_apply, Nat.add_sub_cancel, ↓reduceIte]
    rcases (show k + 2 < n ∨ k + 2 = n by omega) with h | rfl
    · rw [ite_eq_left h, ite_eq_right h.ne]
      ring
    · rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl, Nat.cast_add_one (k + 1)]
      ring

end TauCeti
