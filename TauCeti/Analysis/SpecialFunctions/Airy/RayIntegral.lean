/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.Scorer.Basic
public import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Values
import TauCeti.MeasureTheory.Integral.Exp.PowerDecay

/-!
# Ray integrals of the Airy functions

With `f_z(t) = exp(t³/3 − z t)`, the Airy functions are contour integrals of `f_z` along paths
that run out to infinity in the sectors where `Re t³ → −∞` (DLMF 9.5.4–9.5.5). Written along
the rays from `0`,

`Ai(z) = (2πi)⁻¹ (∫₀^∞ e^{πi/3} f_z(r e^{πi/3}) dr − ∫₀^∞ e^{−πi/3} f_z(r e^{−πi/3}) dr)`,

`Bi(z) = (2π)⁻¹ (2 ∫_{−∞}^0 f_z(r) dr + ∫₀^∞ e^{πi/3} f_z(r e^{πi/3}) dr
  + ∫₀^∞ e^{−πi/3} f_z(r e^{−πi/3}) dr)`.

On a ray `t = r c` with `c³ = −1` the integrand is `exp(−r³/3 + (−c z) r)`, the integrand of the
Scorer function `Hi` at `−c z` (`TauCeti.scorerHi`). So each ray integral is `π Hi` at a rotated
argument, and the two representations follow from the connection formulas between `Ai`,
`Gi = Bi − Hi` and the rotations of `Hi` (DLMF 9.12.12–9.12.13,
`TauCeti.scorerGi_eq_scorerHi_rotations` and its neighbours in
`TauCeti.Analysis.SpecialFunctions.Airy.Scorer.Basic`).

## Main results

* `TauCeti.integrableOn_cexp_cube_div_three_sub_mul` and
  `TauCeti.integral_cexp_cube_div_three_sub_mul_eq_scorerHi`: for `c³ = −1`, the integrand
  `r ↦ f_z(r c)` is integrable on `(0, ∞)` with integral `π Hi(−c z)`;
* `TauCeti.integrableOn_Iic_cexp_cube_div_three_sub_mul` and
  `TauCeti.integral_Iic_cexp_cube_div_three_sub_mul_eq_scorerHi`: `f_z` is integrable on
  `(−∞, 0]` with integral `π Hi(z)`;
* `TauCeti.airyAi_eq_ray_integral`, `TauCeti.airyBi_eq_ray_integral`: the ray integrals
  (DLMF 9.5.4–9.5.5).

## References

* NIST Digital Library of Mathematical Functions, §9.5(i) and §9.12(v),
  <https://dlmf.nist.gov/9.5.i>, <https://dlmf.nist.gov/9.12.v>.

The lean-DLMF project (<https://github.com/bjbraams/lean-DLMF>) states these formulas in
`DLMF/Airy/IntegralRepresentations.lean`, and the connection formulas they rest on in
`DLMF/Airy/Scorer/Representations.lean`, with `Hi` defined by its Maclaurin series; the proofs
here instead start from the integral definition of `Hi`.
-/

public section

noncomputable section

open Complex MeasureTheory Set
open scoped Real

namespace TauCeti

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

/-- The Airy contour integral along the negative real axis is a value of `Hi`:
`∫_{−∞}^0 exp(r³/3 − z r) dr = π Hi(z)`. -/
theorem integral_Iic_cexp_cube_div_three_sub_mul_eq_scorerHi (z : ℂ) :
    ∫ r in Iic (0 : ℝ), cexp ((r : ℂ) ^ 3 / 3 - z * r) = π * scorerHi z := by
  rw [← neg_zero, ← integral_comp_neg_Ioi]
  simp only [cexp_cube_div_three_sub_mul_neg]
  rw [integral_cexp_cube_div_three_sub_mul_eq_scorerHi (by norm_num), neg_neg, one_mul]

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
  have hp := scorerGi_eq_scorerHi_mul_exp_two_pi_mul_I_div_three_add_I_mul_airyAi z
  have hm := scorerGi_eq_scorerHi_mul_exp_neg_two_pi_mul_I_div_three_sub_I_mul_airyAi z
  rw [integral_ray_exp_pi_mul_I_div_three, integral_ray_exp_neg_pi_mul_I_div_three]
  grind [I_sq]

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
  have h := scorerGi_eq_scorerHi_rotations z
  rw [Complex.scorerGi_def] at h
  rw [integral_Iic_cexp_cube_div_three_sub_mul_eq_scorerHi, integral_ray_exp_pi_mul_I_div_three,
    integral_ray_exp_neg_pi_mul_I_div_three]
  grind

end TauCeti
