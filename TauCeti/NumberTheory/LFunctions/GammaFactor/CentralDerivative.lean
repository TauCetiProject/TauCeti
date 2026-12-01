/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The derivative of a completed L-function at a central zero

Weight-two arithmetic L-functions are written in two normalizations: the motivic one, with
centre `s = 1`, and the unitary one, `L_mot(s) = L_unit(s - 1/2)`, with centre `s = 1/2`. The
translation does not change derivatives (`deriv_comp_sub_const`), so `L_mot'(1) = L_unit'(1/2)`.

For the motivic completion `λ(s) = N^(s/2) Γ_ℂ(s) L(s)` with conductor `N ≥ 0`, if `L(1) = 0`
the derivative of the completion factor contributes nothing, and
`λ'(1) = √N · L'(1) / π`, because `Γ_ℂ(1) = 1 / π` (`Complex.Gammaℂ_one`). Here `Γ_ℂ` is
Mathlib's factor `2 (2π)^(-s) Γ(s)`. With the half factor `(2π)^(-s) Γ(s)`, used for instance by
completed L-functions of cusp forms, the constant is halved: `√N · L'(1) / (2π)`.

These are product-rule statements for any function `L` with `L(1) = 0` (if `L` is not
differentiable at `1`, both sides are `0`); no arithmetic
L-function is constructed.

## Main results

* `TauCeti.LFunctions.deriv_cpow_mul_Gammaℂ_mul_at_one`: `λ'(1) = √N · L'(1) / π` at a zero
  of `L` at `1`.
* `TauCeti.LFunctions.deriv_cpow_mul_cpow_mul_Gamma_mul_at_one`: the half-factor version,
  `√N · L'(1) / (2π)`.

## References

* L. Cai, J. Shu and Y. Tian, *Explicit Gross–Zagier and Waldspurger formulae*, §1.2.
-/

public section

open Complex Real

namespace TauCeti.LFunctions

/-- At a zero of `L` at `1`, multiplying by a factor differentiable at `1` and nonzero there
multiplies the derivative at `1` by the factor's value. If `L` is not differentiable at `1`,
neither is the product, and both derivatives are `0`. -/
private lemma deriv_mul_at_one_of_eq_zero {G L : ℂ → ℂ} (hG : DifferentiableAt ℂ G 1)
    (hG1 : G 1 ≠ 0) (h0 : L 1 = 0) :
    deriv (fun s ↦ G s * L s) 1 = G 1 * deriv L 1 := by
  by_cases hL : DifferentiableAt ℂ L 1
  · rw [deriv_fun_mul hG hL, h0, mul_zero, zero_add]
  · have hGL : ¬DifferentiableAt ℂ (fun s ↦ G s * L s) 1 := fun hGL ↦ hL <| by
      have hne : ∀ᶠ s in nhds 1, G s ≠ 0 := hG.continuousAt.eventually_ne hG1
      refine (hGL.mul (hG.inv hG1)).congr_of_eventuallyEq ?_
      filter_upwards [hne] with s hs
      simp only [Pi.mul_apply, Pi.inv_apply]
      rw [mul_comm (G s), mul_assoc, mul_inv_cancel₀ hs, mul_one]
    rw [deriv_zero_of_not_differentiableAt hL, deriv_zero_of_not_differentiableAt hGL, mul_zero]

private lemma differentiableAt_cpow_half {N : ℝ} (hN : 0 < N) :
    DifferentiableAt ℂ (fun s : ℂ ↦ (N : ℂ) ^ (s / 2)) 1 :=
  ((differentiableAt_id.div_const 2).const_cpow
    (Or.inl (ofReal_ne_zero.mpr hN.ne')))

private lemma cpow_half_one {N : ℝ} (hN : 0 ≤ N) : (N : ℂ) ^ ((1 : ℂ) / 2) = (√N : ℝ) := by
  rw [Real.sqrt_eq_rpow, ofReal_cpow hN]
  norm_num

private lemma differentiableAt_Gamma_one : DifferentiableAt ℂ Complex.Gamma 1 :=
  differentiableAt_Gamma 1 fun m h ↦ by
    have := congrArg re h
    simp at this
    linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]

/-- At conductor `0` the completion vanishes near `1`, since `0 ^ (s / 2) = 0` for `s ≠ 0`. -/
private lemma deriv_zero_cpow_mul_at_one (F : ℂ → ℂ) :
    deriv (fun s ↦ (0 : ℂ) ^ (s / 2) * F s) 1 = 0 := by
  have h : (fun s ↦ (0 : ℂ) ^ (s / 2) * F s) =ᶠ[nhds 1] fun _ ↦ 0 := by
    filter_upwards [isOpen_ne.mem_nhds (one_ne_zero : (1 : ℂ) ≠ 0)] with s hs
    simp [zero_cpow (div_ne_zero hs two_ne_zero)]
  rw [h.deriv_eq, deriv_const]

/-- **The derivative of a motivic completion at a central zero.** If `L(1) = 0`, then
`λ(s) = N^(s/2) Γ_ℂ(s) L(s)` has `λ'(1) = √N · L'(1) / π`. -/
theorem deriv_cpow_mul_Gammaℂ_mul_at_one {N : ℝ} (hN : 0 ≤ N) {L : ℂ → ℂ} (h0 : L 1 = 0) :
    deriv (fun s ↦ (N : ℂ) ^ (s / 2) * Gammaℂ s * L s) 1 = (√N : ℝ) / π * deriv L 1 := by
  rcases hN.eq_or_lt with rfl | hN
  · simp only [mul_assoc, Real.sqrt_zero, ofReal_zero, zero_div, zero_mul]
    exact deriv_zero_cpow_mul_at_one _
  have hG : DifferentiableAt ℂ (fun s ↦ (N : ℂ) ^ (s / 2) * Gammaℂ s) 1 := by
    refine (differentiableAt_cpow_half hN).mul ?_
    simp only [funext Gammaℂ_def]
    exact ((differentiableAt_const _).mul
      ((differentiableAt_id.neg).const_cpow (Or.inl (by norm_num [pi_ne_zero])))).mul
      differentiableAt_Gamma_one
  rw [deriv_mul_at_one_of_eq_zero hG ?_ h0, cpow_half_one hN.le, Gammaℂ_one]
  · ring
  rw [cpow_half_one hN.le, Gammaℂ_one]
  have : (0 : ℝ) < √N := Real.sqrt_pos.mpr hN
  exact mul_ne_zero (ofReal_ne_zero.mpr this.ne') (by simp [pi_ne_zero])

/-- **The half-factor convention.** With `(2π)^(-s) Γ(s)` in place of `Γ_ℂ(s)`, the derivative
at a central zero is `√N · L'(1) / (2π)`, half the value of
`deriv_cpow_mul_Gammaℂ_mul_at_one`. -/
theorem deriv_cpow_mul_cpow_mul_Gamma_mul_at_one {N : ℝ} (hN : 0 ≤ N) {L : ℂ → ℂ}
    (h0 : L 1 = 0) :
    deriv (fun s ↦ (N : ℂ) ^ (s / 2) * ((2 * π) ^ (-s) * Complex.Gamma s) * L s) 1 =
      (√N : ℝ) / (2 * π) * deriv L 1 := by
  rcases hN.eq_or_lt with rfl | hN
  · simp only [mul_assoc, Real.sqrt_zero, ofReal_zero, zero_div, zero_mul]
    exact deriv_zero_cpow_mul_at_one _
  have hG : DifferentiableAt ℂ (fun s ↦ (N : ℂ) ^ (s / 2) * ((2 * π) ^ (-s) * Complex.Gamma s)) 1 :=
    (differentiableAt_cpow_half hN).mul
      (((differentiableAt_id.neg).const_cpow (Or.inl (by norm_num [pi_ne_zero]))).mul
        differentiableAt_Gamma_one)
  rw [deriv_mul_at_one_of_eq_zero hG ?_ h0, cpow_half_one hN.le, Complex.Gamma_one,
    cpow_neg_one]
  · field_simp
  rw [cpow_half_one hN.le, Complex.Gamma_one, cpow_neg_one]
  have : (0 : ℝ) < √N := Real.sqrt_pos.mpr hN
  exact mul_ne_zero (ofReal_ne_zero.mpr this.ne') (by simp [pi_ne_zero])

end TauCeti.LFunctions
