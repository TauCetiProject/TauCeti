/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.Scorer
public import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Values
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Airy.Equation
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Ray integrals of the Airy functions and connection formulas of the Scorer functions

With `f_z(t) = exp(t³/3 − z t)`, the Airy functions are contour integrals of `f_z` along paths
that run out to infinity in the sectors where `Re t³ → −∞` (DLMF 9.5.4–9.5.5). Written along
the rays from `0`,

`Ai(z) = (2πi)⁻¹ (∫₀^∞ e^{πi/3} f_z(r e^{πi/3}) dr − ∫₀^∞ e^{−πi/3} f_z(r e^{−πi/3}) dr)`,

`Bi(z) = (2π)⁻¹ (2 ∫_{−∞}^0 f_z(r) dr + ∫₀^∞ e^{πi/3} f_z(r e^{πi/3}) dr
  + ∫₀^∞ e^{−πi/3} f_z(r e^{−πi/3}) dr)`.

On a ray `t = r c` with `c³ = −1` the integrand is `exp(−r³/3 + (−c z) r)`, the integrand of the
Scorer function `Hi` at `−c z` (`TauCeti.scorerHi`). So each ray integral is `π Hi` at a rotated
argument, and the two representations are equivalent to the connection formulas between `Ai`,
`Gi = Bi − Hi` and the rotations of `Hi` (DLMF 9.12.12–9.12.14). These are proved first: for a
cube root of unity `ν`, `z ↦ ν Hi(ν z)` solves the inhomogeneous equation `w'' = z w + 1/π`
(`TauCeti.scorerHi_rotation_ode`), so a combination of such rotations whose coefficients sum to
`0` solves Airy's equation, and it is then identified with `Ai` or `Bi` by its value and
derivative at the origin (`TauCeti.eq_of_airy_ode`), which are Gamma values.

## Main results

* `TauCeti.scorerGi_eq_scorerHi_rotations`:
  `Gi(z) = ½ e^{πi/3} Hi(z e^{−2πi/3}) + ½ e^{−πi/3} Hi(z e^{2πi/3})` (DLMF 9.12.12);
* `TauCeti.scorerGi_eq_scorerHi_mul_exp_two_pi_mul_I_div_three_add_I_mul_airyAi`,
  `TauCeti.scorerGi_eq_scorerHi_mul_exp_neg_two_pi_mul_I_div_three_sub_I_mul_airyAi`:
  `Gi(z) = e^{∓πi/3} Hi(z e^{±2πi/3}) ± i Ai(z)` (DLMF 9.12.13);
* `TauCeti.scorerHi_eq_scorerHi_mul_exp_two_pi_mul_I_div_three_add_airyAi`,
  `TauCeti.scorerHi_eq_scorerHi_mul_exp_neg_two_pi_mul_I_div_three_add_airyAi`:
  `Hi(z) = e^{±2πi/3} Hi(z e^{±2πi/3}) + 2 e^{∓πi/6} Ai(z e^{∓2πi/3})` (DLMF 9.12.14);
* `TauCeti.integrableOn_cexp_cube_div_three_sub_mul` and
  `TauCeti.integral_cexp_cube_div_three_sub_mul_eq_scorerHi`: for `c³ = −1`, the integrand
  `r ↦ f_z(r c)` is integrable on `(0, ∞)` with integral `π Hi(−c z)`;
* `TauCeti.integrableOn_Iic_cexp_cube_div_three_sub_mul`: `f_z` is integrable on `(−∞, 0]`;
* `TauCeti.airyAi_eq_ray_integral`, `TauCeti.airyBi_eq_ray_integral`: the ray integrals
  (DLMF 9.5.4–9.5.5).

## References

* NIST Digital Library of Mathematical Functions, §9.5(i) and §9.12(v),
  <https://dlmf.nist.gov/9.5.i>, <https://dlmf.nist.gov/9.12.v>.

The lean-DLMF project (<https://github.com/bjbraams/lean-DLMF>) states these formulas in
`DLMF/Airy/IntegralRepresentations.lean` and `DLMF/Airy/Scorer/Representations.lean`, with `Hi`
defined by its Maclaurin series; the proofs here instead start from the integral definition of
`Hi` and the uniqueness theorem for Airy's equation.
-/

public section

noncomputable section

open Complex MeasureTheory Set
open scoped Real

namespace TauCeti

/-! ### Values at the origin -/

/-- `(√3)² = 3` in `ℂ`. -/
private theorem sq_ofReal_sqrt_three : (√3 : ℂ) ^ 2 = 3 := by
  rw [sq_ofReal_sqrt (by norm_num), ofReal_ofNat]

/-- `3^{1/2} = √3` in `ℂ`. -/
private theorem three_cpow_half : (3 : ℂ) ^ (1 / 2 : ℂ) = √3 := by
  rw [Real.sqrt_eq_rpow, ofReal_cpow (by norm_num)]
  norm_num

/-- `Hi(0) = ⅔ Bi(0)`, from `Γ(⅓) Γ(⅔) = 2π/√3`. -/
private theorem scorerHi_zero_eq_two_div_three_mul_airyBi_zero :
    scorerHi 0 = 2 / 3 * airyBi 0 := by
  have hG := Gamma_one_third_mul_Gamma_two_thirds
  have h2 : Gamma (2 / 3 : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hs : (√3 : ℂ) ≠ 0 := by simp
  -- `3^{−2/3} · 3 = 3^{−1/6} · √3`, both being `3^{1/3}`.
  have e : (3 : ℂ) ^ (-2 / 3 : ℂ) * 3 = (3 : ℂ) ^ (-1 / 6 : ℂ) * √3 := by
    rw [← three_cpow_half, ← cpow_add _ _ (by norm_num),
      show (3 : ℂ) ^ (-2 / 3 : ℂ) * 3 = (3 : ℂ) ^ (-2 / 3 : ℂ) * (3 : ℂ) ^ (1 : ℂ) by
        rw [cpow_one], ← cpow_add _ _ (by norm_num)]
    norm_num
  rw [scorerHi_zero, airyBi_zero]
  generalize (3 : ℂ) ^ (-2 / 3 : ℂ) = a at e ⊢
  generalize (3 : ℂ) ^ (-1 / 6 : ℂ) = b at e ⊢
  have key : a * Gamma (1 / 3) * Gamma (2 / 3) * 3 = 2 * π * b := by
    rw [mul_assoc a, hG]
    field_simp
    linear_combination e
  field_simp
  linear_combination key

/-- `Hi′(0) = ⅔ Bi′(0)`, from `Γ(⅓) Γ(⅔) = 2π/√3`. -/
private theorem deriv_scorerHi_zero_eq_two_div_three_mul_deriv_airyBi_zero :
    deriv scorerHi 0 = 2 / 3 * deriv airyBi 0 := by
  have hG := Gamma_one_third_mul_Gamma_two_thirds
  have h1 : Gamma (1 / 3 : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hs : (√3 : ℂ) ≠ 0 := by simp
  -- `3^{−1/3} · 3 = 3^{1/6} · √3`, both being `3^{2/3}`.
  have e : (3 : ℂ) ^ (-1 / 3 : ℂ) * 3 = (3 : ℂ) ^ (1 / 6 : ℂ) * √3 := by
    rw [← three_cpow_half, ← cpow_add _ _ (by norm_num),
      show (3 : ℂ) ^ (-1 / 3 : ℂ) * 3 = (3 : ℂ) ^ (-1 / 3 : ℂ) * (3 : ℂ) ^ (1 : ℂ) by
        rw [cpow_one], ← cpow_add _ _ (by norm_num)]
    norm_num
  have hd : deriv scorerHi 0 = (3 : ℂ) ^ (-1 / 3 : ℂ) * Gamma (2 / 3) / π := by
    have h := Nat.iterate_deriv_scorerHi_zero 1
    rw [Function.iterate_one] at h
    rw [h]
    norm_num
  rw [hd, deriv_airyBi_zero]
  generalize (3 : ℂ) ^ (-1 / 3 : ℂ) = a at e ⊢
  generalize (3 : ℂ) ^ (1 / 6 : ℂ) = b at e ⊢
  have key : a * Gamma (1 / 3) * Gamma (2 / 3) * 3 = 2 * π * b := by
    rw [mul_assoc a, hG]
    field_simp
    linear_combination e
  field_simp
  linear_combination key

/-! ### Combinations of rotations of `Hi` -/

/-- The derivative of the rotation `w ↦ ν Hi(ν w)`. -/
private theorem hasDerivAt_mul_scorerHi_mul (ν z : ℂ) :
    HasDerivAt (fun w => ν * scorerHi (ν * w)) (ν ^ 2 * deriv scorerHi (ν * z)) z := by
  have h := ((differentiable_scorerHi (ν * z)).hasDerivAt.comp z
    ((hasDerivAt_id z).const_mul ν)).const_mul ν
  exact h.congr_deriv (by ring)

/-- A combination `∑ aᵢ νᵢ Hi(νᵢ z)` of rotations of `Hi` by cube roots of unity whose
coefficients sum to `0` solves Airy's equation. -/
private theorem scorerHi_rotations_ode {a₁ a₂ a₃ ν₁ ν₂ ν₃ : ℂ} (h₁ : ν₁ ^ 3 = 1)
    (h₂ : ν₂ ^ 3 = 1) (h₃ : ν₃ ^ 3 = 1) (ha : a₁ + a₂ + a₃ = 0) (z : ℂ) :
    deriv^[2] (fun w => a₁ * (ν₁ * scorerHi (ν₁ * w)) + a₂ * (ν₂ * scorerHi (ν₂ * w)) +
        a₃ * (ν₃ * scorerHi (ν₃ * w))) z =
      z * (a₁ * (ν₁ * scorerHi (ν₁ * z)) + a₂ * (ν₂ * scorerHi (ν₂ * z)) +
        a₃ * (ν₃ * scorerHi (ν₃ * z))) := by
  have hc : ∀ g : ℂ → ℂ, Differentiable ℂ g → ContDiffAt ℂ 2 g z :=
    fun g hg => hg.contDiff.contDiffAt
  rw [← iteratedDeriv_eq_iterate, iteratedDeriv_fun_add (hc _ (by fun_prop)) (hc _ (by fun_prop)),
    iteratedDeriv_fun_add (hc _ (by fun_prop)) (hc _ (by fun_prop)),
    iteratedDeriv_const_mul_field a₁, iteratedDeriv_const_mul_field a₂,
    iteratedDeriv_const_mul_field a₃,
    iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
    scorerHi_rotation_ode h₁, scorerHi_rotation_ode h₂, scorerHi_rotation_ode h₃]
  linear_combination (π : ℂ)⁻¹ * ha

/-- An entire solution `w` of Airy's equation is the combination `∑ aᵢ νᵢ Hi(νᵢ z)` of rotations
of `Hi` by cube roots of unity, with coefficients summing to `0`, as soon as the two agree in
value and derivative at the origin. -/
private theorem eq_scorerHi_rotations {w : ℂ → ℂ} (hw : Differentiable ℂ w)
    (hode : ∀ z, deriv^[2] w z = z * w z) {a₁ a₂ a₃ ν₁ ν₂ ν₃ : ℂ} (h₁ : ν₁ ^ 3 = 1)
    (h₂ : ν₂ ^ 3 = 1) (h₃ : ν₃ ^ 3 = 1) (ha : a₁ + a₂ + a₃ = 0)
    (h0 : w 0 = (a₁ * ν₁ + a₂ * ν₂ + a₃ * ν₃) * scorerHi 0)
    (h1 : deriv w 0 = (a₁ * ν₁ ^ 2 + a₂ * ν₂ ^ 2 + a₃ * ν₃ ^ 2) * deriv scorerHi 0) (z : ℂ) :
    w z = a₁ * (ν₁ * scorerHi (ν₁ * z)) + a₂ * (ν₂ * scorerHi (ν₂ * z)) +
      a₃ * (ν₃ * scorerHi (ν₃ * z)) := by
  have hd := (((hasDerivAt_mul_scorerHi_mul ν₁ 0).const_mul a₁).fun_add
    ((hasDerivAt_mul_scorerHi_mul ν₂ 0).const_mul a₂)).fun_add
    ((hasDerivAt_mul_scorerHi_mul ν₃ 0).const_mul a₃)
  refine congrFun (eq_of_airy_ode hw (by fun_prop) hode
    (scorerHi_rotations_ode h₁ h₂ h₃ ha) (w := 0) ?_ ?_) z
  · rw [h0]
    simp only [mul_zero]
    ring
  · rw [h1, hd.deriv]
    simp only [mul_zero]
    ring

/-- `Ai(z) = (i/2) (e^{−πi/3} Hi(z e^{2πi/3}) − e^{πi/3} Hi(z e^{−2πi/3}))`, the difference of
the two cases of DLMF 9.12.13. -/
private theorem airyAi_eq_scorerHi_rotations (z : ℂ) :
    airyAi z = I / 2 * (cexp (-(π * I / 3)) * scorerHi (z * cexp (2 * π * I / 3)) -
      cexp (π * I / 3) * scorerHi (z * cexp (-(2 * π * I / 3)))) := by
  have h := eq_scorerHi_rotations differentiable_airyAi airyAi_ode (a₁ := 0) (ν₁ := 1)
    (a₂ := -I / 2) (ν₂ := cexp (2 * π * I / 3)) (a₃ := I / 2) (ν₃ := cexp (-(2 * π * I / 3)))
    (one_pow 3) exp_two_pi_mul_I_div_three_pow_three exp_neg_two_pi_mul_I_div_three_pow_three
    (by ring) ?_ ?_ z
  · rw [h, ← neg_exp_two_pi_mul_I_div_three, ← neg_exp_neg_two_pi_mul_I_div_three,
      mul_comm z, mul_comm z]
    ring
  · rw [scorerHi_zero_eq_two_div_three_mul_airyBi_zero, airyBi_zero_eq_cpow_mul_airyAi_zero,
      three_cpow_half, exp_two_pi_mul_I_div_three, exp_neg_two_pi_mul_I_div_three]
    linear_combination (airyAi 0 / 2 + 5 / 6 * airyAi 0 * I ^ 2) * sq_ofReal_sqrt_three +
      (5 / 2 * airyAi 0 - √3 * √3 * airyAi 0 / 2) * I_sq
  · rw [deriv_scorerHi_zero_eq_two_div_three_mul_deriv_airyBi_zero,
      deriv_airyBi_zero_eq_neg_cpow_mul_deriv_airyAi_zero, three_cpow_half,
      exp_two_pi_mul_I_div_three, exp_neg_two_pi_mul_I_div_three]
    linear_combination (deriv airyAi 0 / 2 + 5 / 6 * deriv airyAi 0 * I ^ 2) *
      sq_ofReal_sqrt_three + (5 / 2 * deriv airyAi 0 - √3 * √3 * deriv airyAi 0 / 2) * I_sq

/-- `Bi(z) = Hi(z) + ½ e^{−πi/3} Hi(z e^{2πi/3}) + ½ e^{πi/3} Hi(z e^{−2πi/3})`, which is
DLMF 9.12.12 through `Gi = Bi − Hi`. -/
private theorem airyBi_eq_scorerHi_add_rotations (z : ℂ) :
    airyBi z = scorerHi z + 1 / 2 * cexp (-(π * I / 3)) * scorerHi (z * cexp (2 * π * I / 3)) +
      1 / 2 * cexp (π * I / 3) * scorerHi (z * cexp (-(2 * π * I / 3))) := by
  have h := eq_scorerHi_rotations differentiable_airyBi airyBi_ode (a₁ := 1) (ν₁ := 1)
    (a₂ := -1 / 2) (ν₂ := cexp (2 * π * I / 3)) (a₃ := -1 / 2)
    (ν₃ := cexp (-(2 * π * I / 3))) (one_pow 3) exp_two_pi_mul_I_div_three_pow_three
    exp_neg_two_pi_mul_I_div_three_pow_three (by ring) ?_ ?_ z
  · rw [h, ← neg_exp_two_pi_mul_I_div_three, ← neg_exp_neg_two_pi_mul_I_div_three,
      mul_comm z, mul_comm z]
    simp only [one_mul]
    ring
  · rw [scorerHi_zero_eq_two_div_three_mul_airyBi_zero, exp_two_pi_mul_I_div_three,
      exp_neg_two_pi_mul_I_div_three]
    ring
  · rw [deriv_scorerHi_zero_eq_two_div_three_mul_deriv_airyBi_zero, exp_two_pi_mul_I_div_three,
      exp_neg_two_pi_mul_I_div_three]
    linear_combination (deriv airyBi 0 * I ^ 2 / 6) * sq_ofReal_sqrt_three +
      (deriv airyBi 0 / 2) * I_sq

/-! ### Connection formulas of the Scorer functions -/

/-- **Connection formula** `Gi(z) = ½ e^{πi/3} Hi(z e^{−2πi/3}) + ½ e^{−πi/3} Hi(z e^{2πi/3})`
(DLMF 9.12.12). -/
theorem scorerGi_eq_scorerHi_rotations (z : ℂ) :
    scorerGi z = 1 / 2 * cexp (π * I / 3) * scorerHi (z * cexp (-(2 * π * I / 3))) +
      1 / 2 * cexp (-(π * I / 3)) * scorerHi (z * cexp (2 * π * I / 3)) := by
  rw [Complex.scorerGi_def, airyBi_eq_scorerHi_add_rotations]
  ring

/-- **Connection formula** `Gi(z) = e^{−πi/3} Hi(z e^{2πi/3}) + i Ai(z)` (DLMF 9.12.13,
`ε = 1`). -/
theorem scorerGi_eq_scorerHi_mul_exp_two_pi_mul_I_div_three_add_I_mul_airyAi (z : ℂ) :
    scorerGi z = cexp (-(π * I / 3)) * scorerHi (z * cexp (2 * π * I / 3)) + I * airyAi z := by
  rw [scorerGi_eq_scorerHi_rotations, airyAi_eq_scorerHi_rotations]
  linear_combination (-(1 / 2) * cexp (-(π * I / 3)) * scorerHi (z * cexp (2 * π * I / 3)) +
    1 / 2 * cexp (π * I / 3) * scorerHi (z * cexp (-(2 * π * I / 3)))) * I_sq

/-- **Connection formula** `Gi(z) = e^{πi/3} Hi(z e^{−2πi/3}) − i Ai(z)` (DLMF 9.12.13,
`ε = −1`). -/
theorem scorerGi_eq_scorerHi_mul_exp_neg_two_pi_mul_I_div_three_sub_I_mul_airyAi (z : ℂ) :
    scorerGi z = cexp (π * I / 3) * scorerHi (z * cexp (-(2 * π * I / 3))) - I * airyAi z := by
  rw [scorerGi_eq_scorerHi_rotations, airyAi_eq_scorerHi_rotations]
  linear_combination (1 / 2 * cexp (-(π * I / 3)) * scorerHi (z * cexp (2 * π * I / 3)) -
    1 / 2 * cexp (π * I / 3) * scorerHi (z * cexp (-(2 * π * I / 3)))) * I_sq

/-- `z e^{−2πi/3} e^{2πi/3} = z`. -/
private theorem mul_exp_neg_two_pi_mul_I_div_three_mul_exp_two_pi_mul_I_div_three (z : ℂ) :
    z * cexp (-(2 * π * I / 3)) * cexp (2 * π * I / 3) = z := by
  rw [mul_assoc z, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

/-- `z e^{2πi/3} e^{−2πi/3} = z`. -/
private theorem mul_exp_two_pi_mul_I_div_three_mul_exp_neg_two_pi_mul_I_div_three (z : ℂ) :
    z * cexp (2 * π * I / 3) * cexp (-(2 * π * I / 3)) = z := by
  rw [mul_assoc z, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]

/-- `z (e^{2πi/3})² = z e^{−2πi/3}`. -/
private theorem mul_exp_two_pi_mul_I_div_three_mul_exp_two_pi_mul_I_div_three (z : ℂ) :
    z * cexp (2 * π * I / 3) * cexp (2 * π * I / 3) = z * cexp (-(2 * π * I / 3)) := by
  rw [mul_assoc z, exp_two_pi_mul_I_div_three, exp_neg_two_pi_mul_I_div_three]
  linear_combination z * (I ^ 2 / 4 * sq_ofReal_sqrt_three + 3 / 4 * I_sq)

/-- `z (e^{−2πi/3})² = z e^{2πi/3}`. -/
private theorem mul_exp_neg_two_pi_mul_I_div_three_mul_exp_neg_two_pi_mul_I_div_three (z : ℂ) :
    z * cexp (-(2 * π * I / 3)) * cexp (-(2 * π * I / 3)) = z * cexp (2 * π * I / 3) := by
  rw [mul_assoc z, exp_two_pi_mul_I_div_three, exp_neg_two_pi_mul_I_div_three]
  linear_combination z * (I ^ 2 / 4 * sq_ofReal_sqrt_three + 3 / 4 * I_sq)

/-- **Connection formula** `Hi(z) = e^{2πi/3} Hi(z e^{2πi/3}) + 2 e^{−πi/6} Ai(z e^{−2πi/3})`
(DLMF 9.12.14, `ε = 1`). -/
theorem scorerHi_eq_scorerHi_mul_exp_two_pi_mul_I_div_three_add_airyAi (z : ℂ) :
    scorerHi z = cexp (2 * π * I / 3) * scorerHi (z * cexp (2 * π * I / 3)) +
      2 * cexp (-(π * I / 6)) * airyAi (z * cexp (-(2 * π * I / 3))) := by
  rw [airyAi_eq_scorerHi_rotations,
    mul_exp_neg_two_pi_mul_I_div_three_mul_exp_two_pi_mul_I_div_three,
    mul_exp_neg_two_pi_mul_I_div_three_mul_exp_neg_two_pi_mul_I_div_three]
  generalize scorerHi z = A
  generalize scorerHi (z * cexp (2 * π * I / 3)) = B
  rw [exp_two_pi_mul_I_div_three, exp_neg_pi_mul_I_div_six, exp_neg_pi_mul_I_div_three,
    exp_pi_mul_I_div_three]
  linear_combination (I ^ 2 * B / 4 + I ^ 2 * A / 4) * sq_ofReal_sqrt_three +
    (B / 2 + A - √3 * I * B / 4 - √3 * I * A / 4) * I_sq

/-- **Connection formula** `Hi(z) = e^{−2πi/3} Hi(z e^{−2πi/3}) + 2 e^{πi/6} Ai(z e^{2πi/3})`
(DLMF 9.12.14, `ε = −1`). -/
theorem scorerHi_eq_scorerHi_mul_exp_neg_two_pi_mul_I_div_three_add_airyAi (z : ℂ) :
    scorerHi z = cexp (-(2 * π * I / 3)) * scorerHi (z * cexp (-(2 * π * I / 3))) +
      2 * cexp (π * I / 6) * airyAi (z * cexp (2 * π * I / 3)) := by
  rw [airyAi_eq_scorerHi_rotations,
    mul_exp_two_pi_mul_I_div_three_mul_exp_two_pi_mul_I_div_three,
    mul_exp_two_pi_mul_I_div_three_mul_exp_neg_two_pi_mul_I_div_three]
  generalize scorerHi z = A
  generalize scorerHi (z * cexp (-(2 * π * I / 3))) = B
  rw [exp_neg_two_pi_mul_I_div_three, exp_pi_mul_I_div_six, exp_neg_pi_mul_I_div_three,
    exp_pi_mul_I_div_three]
  linear_combination (I ^ 2 * B / 4 + I ^ 2 * A / 4) * sq_ofReal_sqrt_three +
    (B / 2 + A + √3 * I * B / 4 + √3 * I * A / 4) * I_sq

/-! ### Ray integrals -/

/-- On a ray `t = r c` with `c³ = −1`, the integrand `exp(t³/3 − z t)` of the Airy contour
integrals is the integrand of `Hi` at `−c z`. -/
private theorem cexp_cube_div_three_sub_mul_eq {c : ℂ} (hc : c ^ 3 = -1) (z : ℂ) (r : ℝ) :
    cexp (((r : ℂ) * c) ^ 3 / 3 - z * ((r : ℂ) * c)) = cexp (-(r : ℂ) ^ 3 / 3 + -c * z * r) := by
  rw [mul_pow, hc]
  ring_nf

/-- For `c³ = −1`, the integrand `r ↦ exp((r c)³/3 − z r c)` of the Airy contour integrals along
the ray through `c` is integrable on `(0, ∞)`. -/
theorem integrableOn_cexp_cube_div_three_sub_mul {c : ℂ} (hc : c ^ 3 = -1) (z : ℂ) :
    IntegrableOn (fun r : ℝ => cexp (((r : ℂ) * c) ^ 3 / 3 - z * ((r : ℂ) * c))) (Ioi 0) := by
  simpa only [cexp_cube_div_three_sub_mul_eq hc] using
    Complex.integrableOn_cexp_neg_cube_div_three_add_mul (-c * z)

/-- For `c³ = −1`, the Airy contour integral along the ray through `c` is a value of `Hi`:
`∫₀^∞ exp((r c)³/3 − z r c) dr = π Hi(−c z)`. -/
theorem integral_cexp_cube_div_three_sub_mul_eq_scorerHi {c : ℂ} (hc : c ^ 3 = -1) (z : ℂ) :
    ∫ r in Ioi (0 : ℝ), cexp (((r : ℂ) * c) ^ 3 / 3 - z * ((r : ℂ) * c)) =
      π * scorerHi (-c * z) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [cexp_cube_div_three_sub_mul_eq hc, Complex.scorerHi_def]
  field_simp

/-- `(−1)` as a cube root of `−1`: the negative real axis is a ray of the Airy integrand. -/
private theorem cexp_cube_div_three_sub_mul_neg (z : ℂ) (r : ℝ) :
    cexp (((-r : ℝ) : ℂ) ^ 3 / 3 - z * ((-r : ℝ) : ℂ)) =
      cexp (((r : ℂ) * -1) ^ 3 / 3 - z * ((r : ℂ) * -1)) := by
  push_cast
  ring_nf

/-- The integrand `r ↦ exp(r³/3 − z r)` of the Airy contour integrals is integrable on the
negative real axis `(−∞, 0]`. -/
theorem integrableOn_Iic_cexp_cube_div_three_sub_mul (z : ℂ) :
    IntegrableOn (fun r : ℝ => cexp ((r : ℂ) ^ 3 / 3 - z * r)) (Iic 0) := by
  have h : IntegrableOn (fun r : ℝ => cexp (((-r : ℝ) : ℂ) ^ 3 / 3 - z * ((-r : ℝ) : ℂ)))
      (Ioi (-0)) := by
    rw [neg_zero]
    simpa only [cexp_cube_div_three_sub_mul_neg] using
      integrableOn_cexp_cube_div_three_sub_mul (c := -1) (by norm_num) z
  rw [integrableOn_Iic_iff_integrableOn_Iio]
  simpa only [neg_neg] using h.comp_neg_Iio

/-- `∫_{−∞}^0 exp(r³/3 − z r) dr = π Hi(z)`. -/
private theorem integral_Iic_cexp_cube_div_three_sub_mul (z : ℂ) :
    ∫ r in Iic (0 : ℝ), cexp ((r : ℂ) ^ 3 / 3 - z * r) = π * scorerHi z := by
  rw [← neg_zero, ← integral_comp_neg_Ioi]
  simp only [cexp_cube_div_three_sub_mul_neg]
  rw [integral_cexp_cube_div_three_sub_mul_eq_scorerHi (by norm_num), neg_neg, one_mul]

/-- `(e^{πi/3})³ = −1`. -/
private theorem exp_pi_mul_I_div_three_pow_three : cexp (π * I / 3) ^ 3 = -1 := by
  rw [← neg_exp_neg_two_pi_mul_I_div_three, neg_pow, exp_neg_two_pi_mul_I_div_three_pow_three]
  norm_num

/-- `(e^{−πi/3})³ = −1`. -/
private theorem exp_neg_pi_mul_I_div_three_pow_three : cexp (-(π * I / 3)) ^ 3 = -1 := by
  rw [← neg_exp_two_pi_mul_I_div_three, neg_pow, exp_two_pi_mul_I_div_three_pow_three]
  norm_num

/-- The ray integral through `e^{πi/3}`:
`∫₀^∞ e^{πi/3} f_z(r e^{πi/3}) dr = e^{πi/3} π Hi(z e^{−2πi/3})`. -/
private theorem integral_ray_exp_pi_mul_I_div_three (z : ℂ) :
    ∫ r in Ioi (0 : ℝ), cexp (π * I / 3) *
        cexp (((r : ℂ) * cexp (π * I / 3)) ^ 3 / 3 - z * ((r : ℂ) * cexp (π * I / 3))) =
      cexp (π * I / 3) * (π * scorerHi (z * cexp (-(2 * π * I / 3)))) := by
  have hneg : -cexp (π * I / 3) = cexp (-(2 * π * I / 3)) := by
    rw [← neg_exp_neg_two_pi_mul_I_div_three, neg_neg]
  rw [integral_const_mul,
    integral_cexp_cube_div_three_sub_mul_eq_scorerHi exp_pi_mul_I_div_three_pow_three, hneg,
    mul_comm (cexp (-(2 * π * I / 3))) z]

/-- The ray integral through `e^{−πi/3}`:
`∫₀^∞ e^{−πi/3} f_z(r e^{−πi/3}) dr = e^{−πi/3} π Hi(z e^{2πi/3})`. -/
private theorem integral_ray_exp_neg_pi_mul_I_div_three (z : ℂ) :
    ∫ r in Ioi (0 : ℝ), cexp (-(π * I / 3)) *
        cexp (((r : ℂ) * cexp (-(π * I / 3))) ^ 3 / 3 - z * ((r : ℂ) * cexp (-(π * I / 3)))) =
      cexp (-(π * I / 3)) * (π * scorerHi (z * cexp (2 * π * I / 3))) := by
  have hneg : -cexp (-(π * I / 3)) = cexp (2 * π * I / 3) := by
    rw [← neg_exp_two_pi_mul_I_div_three, neg_neg]
  rw [integral_const_mul,
    integral_cexp_cube_div_three_sub_mul_eq_scorerHi exp_neg_pi_mul_I_div_three_pow_three, hneg,
    mul_comm (cexp (2 * π * I / 3)) z]

/-- **The ray integral of `Ai`** (DLMF 9.5.4): with `f_z(t) = exp(t³/3 − z t)`,
`Ai(z) = (2πi)⁻¹ (∫₀^∞ e^{πi/3} f_z(r e^{πi/3}) dr − ∫₀^∞ e^{−πi/3} f_z(r e^{−πi/3}) dr)`.
Both integrands are integrable on `(0, ∞)` (`TauCeti.integrableOn_cexp_cube_div_three_sub_mul`). -/
theorem airyAi_eq_ray_integral (z : ℂ) :
    airyAi z = (2 * π * I)⁻¹ *
      ((∫ r in Ioi (0 : ℝ), cexp (π * I / 3) *
          cexp (((r : ℂ) * cexp (π * I / 3)) ^ 3 / 3 - z * ((r : ℂ) * cexp (π * I / 3)))) -
        ∫ r in Ioi (0 : ℝ), cexp (-(π * I / 3)) *
          cexp (((r : ℂ) * cexp (-(π * I / 3))) ^ 3 / 3 -
            z * ((r : ℂ) * cexp (-(π * I / 3))))) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hc : (2 * π * I)⁻¹ * π = -I / 2 := by
    rw [inv_mul_eq_div, div_eq_iff (by simp [hπ, I_ne_zero])]
    linear_combination π * I_sq
  rw [integral_ray_exp_pi_mul_I_div_three, integral_ray_exp_neg_pi_mul_I_div_three,
    airyAi_eq_scorerHi_rotations]
  linear_combination (cexp (-(π * I / 3)) * scorerHi (z * cexp (2 * π * I / 3)) -
    cexp (π * I / 3) * scorerHi (z * cexp (-(2 * π * I / 3)))) * hc

/-- **The ray integral of `Bi`** (DLMF 9.5.5): with `f_z(t) = exp(t³/3 − z t)`,
`Bi(z) = (2π)⁻¹ (2 ∫_{−∞}^0 f_z(r) dr + ∫₀^∞ e^{πi/3} f_z(r e^{πi/3}) dr
  + ∫₀^∞ e^{−πi/3} f_z(r e^{−πi/3}) dr)`.
All three integrands are integrable (`TauCeti.integrableOn_Iic_cexp_cube_div_three_sub_mul`,
`TauCeti.integrableOn_cexp_cube_div_three_sub_mul`). -/
theorem airyBi_eq_ray_integral (z : ℂ) :
    airyBi z = (2 * π : ℂ)⁻¹ *
      (2 * (∫ r in Iic (0 : ℝ), cexp ((r : ℂ) ^ 3 / 3 - z * r)) +
        (∫ r in Ioi (0 : ℝ), cexp (π * I / 3) *
          cexp (((r : ℂ) * cexp (π * I / 3)) ^ 3 / 3 - z * ((r : ℂ) * cexp (π * I / 3)))) +
        ∫ r in Ioi (0 : ℝ), cexp (-(π * I / 3)) *
          cexp (((r : ℂ) * cexp (-(π * I / 3))) ^ 3 / 3 -
            z * ((r : ℂ) * cexp (-(π * I / 3))))) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hc : (2 * π : ℂ)⁻¹ * π = 1 / 2 := by
    field_simp
  rw [integral_Iic_cexp_cube_div_three_sub_mul, integral_ray_exp_pi_mul_I_div_three,
    integral_ray_exp_neg_pi_mul_I_div_three, airyBi_eq_scorerHi_add_rotations]
  linear_combination (-(2 * scorerHi z + cexp (π * I / 3) * scorerHi (z * cexp (-(2 * π * I / 3))) +
    cexp (-(π * I / 3)) * scorerHi (z * cexp (2 * π * I / 3)))) * hc

end TauCeti
