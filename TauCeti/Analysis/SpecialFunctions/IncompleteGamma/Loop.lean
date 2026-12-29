/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Erf.IncompleteGamma
import TauCeti.Analysis.Complex.IntegerCompl
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# The unit-circle integral for the lower incomplete Gamma function

In Hankel's loop formula (DLMF 8.6.8), parametrizing the unit circle by `exp(iθ)` for
`-π ≤ θ ≤ π` keeps track of the argument on both banks of the cut. Pairing the two
semicircles gives the cosine integral (DLMF 8.6.1).

The circle integral itself is `2π γ*(a, z) / Γ(1 - a)` for every complex `a` and `z`.
In particular it gives a representation of Tricomi's function even at nonpositive
integral orders, where the lower incomplete Gamma function has poles.

## References

* NIST Digital Library of Mathematical Functions, [§8.6](https://dlmf.nist.gov/8.6),
  equations 8.6.8 and 8.6.1.

Evaluating the circle integral by the increment of a primitive from `-π` to `π` follows
B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/Gamma/HankelAndPrymConvergence.lean`
(`HankelContour.hasDerivAt_upperIncompleteGammaOnLog_circle`,
`HankelContour.integral_circle_eq_upperIncompleteGammaOnLog`). Here the primitive uses
Tricomi's `γ*`, and continuity extends the identity to all orders.
-/

open scoped Real

namespace Complex

-- A primitive along the lifted circle. The recurrence cancels the term containing γ*(a + 1).
private theorem hasDerivAt_tricomiIncompleteGamma_circle (a z : ℂ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => cexp (t * a * I) *
        tricomiIncompleteGamma a (-(z * cexp (t * I))) * -I)
      ((Gamma a)⁻¹ * cexp (θ * a * I + z * cexp (θ * I))) θ := by
  have h := hasDerivAt_id' (θ : ℂ)
  have hf := ((h.mul_const a).mul_const I).cexp
  have hg := (((h.mul_const I).cexp).const_mul z).neg
  refine ((hf.mul ((hasDerivAt_tricomiIncompleteGamma a _).comp _ hg)).mul_const (-I)).comp_ofReal
    |>.congr_deriv ?_
  dsimp only [Function.comp_apply, Pi.neg_apply]
  rw [tricomiIncompleteGamma_eq_mul_tricomiIncompleteGamma_add_one a, neg_neg,
    one_div_Gamma_eq_self_mul_one_div_Gamma_add_one, exp_add, div_eq_mul_inv]
  linear_combination -a * cexp (θ * a * I) * cexp (z * cexp (θ * I)) *
    (Gamma (a + 1))⁻¹ * I_sq

/-- The unit-circle integral in DLMF 8.6.8, evaluated for all orders using the entire
reciprocal Gamma function. The integral vanishes at positive integral orders. -/
public theorem integral_exp_eq_mul_tricomiIncompleteGamma (a z : ℂ) :
    (∫ θ in -π..π, cexp (θ * a * I + z * cexp (θ * I))) =
      2 * π / Gamma (1 - a) * tricomiIncompleteGamma a z := by
  have hL : Continuous fun b : ℂ => ∫ θ in -π..π, cexp (θ * b * I + z * cexp (θ * I)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _
  have hR : Continuous fun b : ℂ => 2 * π / Gamma (1 - b) * tricomiIncompleteGamma b z := by
    simp only [div_eq_mul_inv]
    exact (continuous_const.mul (differentiable_one_div_Gamma.continuous.comp
      (by fun_prop))).mul (differentiable_tricomiIncompleteGamma_left z).continuous
  refine congrFun (eq_of_forall_ne_intCast hL hR fun b hb => ?_) a
  have hb' : ∀ n : ℕ, b ≠ -n := fun n => by simpa using hb (-n)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -π) (b := π)
    (fun θ _ => hasDerivAt_tricomiIncompleteGamma_circle b z θ)
    (by apply Continuous.intervalIntegrable; fun_prop)
  simp only [intervalIntegral.integral_const_mul, ofReal_neg, neg_mul, exp_neg_pi_mul_I,
    exp_pi_mul_I, mul_neg_one, neg_neg] at h
  have hs := two_sin (π * b)
  rw [neg_mul] at hs
  apply mul_left_cancel₀ (inv_ne_zero (Gamma_ne_zero hb'))
  rw [h, mul_div_assoc, ← Gamma_mul_sin_pi_mul hb']
  calc
    _ = 2 * sin (π * b) * tricomiIncompleteGamma b z := by rw [hs]; ring
    _ = _ := by field_simp [Gamma_ne_zero hb']

/-- Tricomi's function as a unit-circle integral for every order except a positive integer.
In particular this form is valid at the poles of `Γ(a)`. -/
public theorem tricomiIncompleteGamma_eq_mul_integral_exp {a : ℂ} (ha : ∀ n : ℕ, a ≠ n + 1)
    (z : ℂ) :
    tricomiIncompleteGamma a z =
      Gamma (1 - a) / (2 * π) * ∫ θ in -π..π, cexp (θ * a * I + z * cexp (θ * I)) := by
  have hΓ : Gamma (1 - a) ≠ 0 := Gamma_ne_zero fun n h => ha n (by linear_combination -h)
  rw [integral_exp_eq_mul_tricomiIncompleteGamma]
  field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero]

/-- **Hankel's loop formula for the lower incomplete Gamma function** (DLMF 8.6.8),
with the unit circle traversed counterclockwise from `-1`. At nonpositive integers
both sides have Lean's junk value zero. -/
public theorem lowerIncompleteGamma_eq_mul_integral_exp {a : ℂ} (ha : ∀ n : ℕ, a ≠ n + 1)
    (z : ℂ) :
    lowerIncompleteGamma a z = z ^ a / (2 * sin (π * a)) *
      ∫ θ in -π..π, cexp (θ * a * I + z * cexp (θ * I)) := by
  rw [lowerIncompleteGamma_def, regularizedGamma_def, tricomiIncompleteGamma_eq_mul_integral_exp ha]
  have hc : Gamma a * (z ^ a * (Gamma (1 - a) / (2 * π))) = z ^ a / (2 * sin (π * a)) := by
    rw [← mul_div_assoc, ← mul_div_assoc, mul_left_comm, Gamma_mul_Gamma_one_sub]
    simp only [div_eq_mul_inv, mul_inv]
    field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero]
  rw [← mul_assoc (z ^ a), ← mul_assoc (Gamma a), hc]

/-- **The cosine integral for the lower incomplete Gamma function** (DLMF 8.6.1).
The argument and order may both be complex. As in the loop formula, the identity
at nonpositive integers uses the junk value zero. -/
public theorem lowerIncompleteGamma_eq_integral_exp_mul_cos {a : ℂ} (ha : ∀ n : ℕ, a ≠ n + 1)
    (z : ℂ) :
    lowerIncompleteGamma a z = z ^ a / sin (π * a) *
      ∫ θ in (0 : ℝ)..π, cexp (z * cos θ) * cos (a * θ + z * sin θ) := by
  let f (θ : ℝ) := cexp (θ * a * I + z * cexp (θ * I))
  have hf : Continuous f := by unfold f; fun_prop
  have hfold := intervalIntegral.integral_sub_integral_eq_integral_comp_neg_add
    (hf.intervalIntegrable (-π) π) (hf.intervalIntegrable (-0) 0)
  rw [neg_zero, intervalIntegral.integral_same, sub_zero] at hfold
  have hpair : (∫ θ in -π..π, f θ) =
      2 * ∫ θ in (0 : ℝ)..π, cexp (z * cos θ) * cos (a * θ + z * sin θ) := by
    rw [hfold, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [f, ofReal_neg, exp_mul_I, cos_neg, sin_neg]
    rw [mul_left_comm (2 : ℂ), two_cos, mul_add (cexp _)]
    simp only [← exp_add]
    ring_nf
  rw [lowerIncompleteGamma_eq_mul_integral_exp ha, hpair, ← mul_assoc, div_mul_eq_div_div_swap,
    div_mul_cancel₀ _ two_ne_zero]

end Complex

open Complex in
/-- At order `1/2` and argument `1`, half the loop integral is `√π erf(1)`. -/
public theorem TauCeti.half_mul_integral_exp_eq_sqrt_pi_mul_erf_one :
    1 / 2 * (∫ θ in -π..π, cexp (θ / 2 * I + cexp (θ * I))) =
      (Real.sqrt π : ℂ) * TauCeti.Real.erf 1 := by
  have ha (n : ℕ) : (1 / 2 : ℂ) ≠ n + 1 := by
    intro h
    have he := congrArg re h
    norm_num at he
    linarith [Nat.cast_nonneg (α := ℝ) n]
  calc
    _ = lowerIncompleteGamma (1 / 2) 1 := by
      rw [lowerIncompleteGamma_eq_mul_integral_exp ha]
      simp only [one_cpow, mul_one_div, sin_pi_div_two, mul_one, one_mul]
    _ = _ := by
      rw [← TauCeti.Complex.erf_ofReal, ofReal_one,
        TauCeti.Complex.erf_eq_lowerIncompleteGamma (z := 1) (by simp), one_pow,
        mul_div_cancel₀ _ (ofReal_ne_zero.2 (by positivity))]
