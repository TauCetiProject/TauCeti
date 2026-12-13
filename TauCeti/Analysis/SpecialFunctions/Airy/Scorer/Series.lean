/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.Scorer.Basic
import TauCeti.Analysis.SpecialFunctions.Airy.Scorer.Values
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Values

/-!
# Maclaurin series and an absolutely convergent integral for `Gi`

The connection formula (DLMF 9.12.12)

`Gi(z) = ½ e^{πi/3} Hi(z e^{−2πi/3}) + ½ e^{−πi/3} Hi(z e^{2πi/3})`

transfers representations of `Hi` to `Gi`. Applied to the Maclaurin series of `Hi` and `Hi′`
(DLMF 9.12.17–9.12.18) it multiplies the `k`-th term by
`½ e^{πi/3} e^{−2πik/3} + ½ e^{−πi/3} e^{2πik/3} = cos((2k − 1)π/3)`, which gives the Maclaurin
series of `Gi` and `Gi′` (DLMF 9.12.15–9.12.16). Applied to the defining integral of `Hi`
(DLMF 9.12.20) it combines the two exponentials `exp(z e^{∓2πi/3} t)` into a cosine, which gives
the integral `Gi(z) = −π⁻¹ ∫₀^∞ exp(−t³/3 − z t/2) cos(√3 z t/2 + 2π/3) dt` (DLMF 9.12.21),
absolutely convergent for every complex `z`.

## Main results

* `TauCeti.hasSum_scorerGi`: the Maclaurin series of `Gi` (DLMF 9.12.15).
* `TauCeti.deriv_scorerGi_eq_deriv_scorerHi_rotations`: the derivative of the connection formula
  DLMF 9.12.12.
* `TauCeti.hasSum_deriv_scorerGi`: the Maclaurin series of `Gi′` (DLMF 9.12.16).
* `Complex.integrableOn_cexp_neg_cube_div_three_sub_mul_cos`: the integrand of DLMF 9.12.21 is
  integrable on `(0, ∞)` for every `z`.
* `TauCeti.scorerGi_eq_neg_integral_cexp_mul_cos`: the integral representation of `Gi`
  (DLMF 9.12.21).

## References

* NIST Digital Library of Mathematical Functions, §9.12, <https://dlmf.nist.gov/9.12>.

The statements follow B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/Airy/Scorer/Representations.lean` (`scorerGiSeries_eq` and the series of `Gi′`, and
`scorerGi_exp_cos_integral`); the proofs here derive them from the connection formula 9.12.12
instead of the differential equation used there.
-/

public section

noncomputable section

open Complex MeasureTheory Set
open scoped Nat Real

namespace TauCeti

/-- The weights of the two rotations in the connection formula DLMF 9.12.12, applied to the
`k`-th powers of the rotations: `½ e^{πi/3} e^{−2πik/3} + ½ e^{−πi/3} e^{2πik/3}
= cos((2k − 1)π/3)`. -/
private theorem half_exp_mul_pow_add_half_exp_mul_pow (k : ℕ) :
    1 / 2 * cexp (π * I / 3) * cexp (-(2 * π * I / 3)) ^ k +
        1 / 2 * cexp (-(π * I / 3)) * cexp (2 * π * I / 3) ^ k =
      (Real.cos ((2 * k - 1) * π / 3) : ℂ) := by
  rw [ofReal_cos, ← exp_natCast_mul, ← exp_natCast_mul]
  simp only [mul_assoc, ← exp_add]
  rw [show cos _ = (2 * cos _) / 2 by ring, two_cos]
  push_cast
  ring_nf

/-- **Maclaurin series of `Gi`** (DLMF 9.12.15):
`Gi(z) = 3^{−2/3} π⁻¹ ∑ₖ cos((2k − 1)π/3) Γ((k + 1)/3) (3^{1/3} z)^k / k!` for every `z`. -/
theorem hasSum_scorerGi (z : ℂ) :
    HasSum (fun k : ℕ => (3 : ℂ) ^ (-(2 / 3 : ℂ)) / π * (Real.cos ((2 * k - 1) * π / 3) : ℂ) *
      Gamma ((k + 1) / 3) * ((3 : ℂ) ^ (1 / 3 : ℂ) * z) ^ k / k !) (scorerGi z) := by
  rw [scorerGi_eq_scorerHi_rotations]
  convert ((hasSum_scorerHi (z * cexp (-(2 * π * I / 3)))).mul_left
    (1 / 2 * cexp (π * I / 3))).add ((hasSum_scorerHi (z * cexp (2 * π * I / 3))).mul_left
    (1 / 2 * cexp (-(π * I / 3)))) using 1
  funext k
  rw [← half_exp_mul_pow_add_half_exp_mul_pow k, ← mul_assoc _ z, ← mul_assoc _ z, mul_pow,
    mul_pow]
  ring

/-- **The derivative of the connection formula** DLMF 9.12.12:
`Gi′(z) = ½ e^{πi/3} e^{−2πi/3} Hi′(z e^{−2πi/3}) + ½ e^{−πi/3} e^{2πi/3} Hi′(z e^{2πi/3})`. -/
theorem deriv_scorerGi_eq_deriv_scorerHi_rotations (z : ℂ) :
    deriv scorerGi z =
      1 / 2 * cexp (π * I / 3) * cexp (-(2 * π * I / 3)) *
          deriv scorerHi (z * cexp (-(2 * π * I / 3))) +
        1 / 2 * cexp (-(π * I / 3)) * cexp (2 * π * I / 3) *
          deriv scorerHi (z * cexp (2 * π * I / 3)) := by
  have hrot (c : ℂ) : HasDerivAt (fun w => scorerHi (w * c)) (deriv scorerHi (z * c) * c) z :=
    (differentiable_scorerHi (z * c)).hasDerivAt.comp z ((hasDerivAt_id z).mul_const c)
      |>.congr_deriv (by rw [one_mul])
  rw [funext scorerGi_eq_scorerHi_rotations]
  exact (((hrot _).const_mul _).add ((hrot _).const_mul _)).deriv.trans (by ring)

/-- **Maclaurin series of `Gi′`** (DLMF 9.12.16):
`Gi′(z) = 3^{−1/3} π⁻¹ ∑ₖ cos((2k + 1)π/3) Γ((k + 2)/3) (3^{1/3} z)^k / k!` for every `z`. -/
theorem hasSum_deriv_scorerGi (z : ℂ) :
    HasSum (fun k : ℕ => (3 : ℂ) ^ (-(1 / 3 : ℂ)) / π * (Real.cos ((2 * k + 1) * π / 3) : ℂ) *
      Gamma ((k + 2) / 3) * ((3 : ℂ) ^ (1 / 3 : ℂ) * z) ^ k / k !) (deriv scorerGi z) := by
  rw [deriv_scorerGi_eq_deriv_scorerHi_rotations]
  convert ((hasSum_deriv_scorerHi (z * cexp (-(2 * π * I / 3)))).mul_left
    (1 / 2 * cexp (π * I / 3) * cexp (-(2 * π * I / 3)))).add
    ((hasSum_deriv_scorerHi (z * cexp (2 * π * I / 3))).mul_left
    (1 / 2 * cexp (-(π * I / 3)) * cexp (2 * π * I / 3))) using 1
  funext k
  have hcos : (Real.cos ((2 * k + 1) * π / 3) : ℂ) = Real.cos ((2 * (k + 1 : ℕ) - 1) * π / 3) := by
    push_cast
    ring_nf
  rw [hcos, ← half_exp_mul_pow_add_half_exp_mul_pow (k + 1), ← mul_assoc _ z, ← mul_assoc _ z,
    mul_pow, mul_pow]
  ring

/-- The integrand of DLMF 9.12.21 is the combination of the integrands of `Hi` at the two
rotations of DLMF 9.12.12:
`−exp(−t³/3 − z t/2) cos(√3 z t/2 + 2π/3)
  = ½ e^{πi/3} exp(−t³/3 + z e^{−2πi/3} t) + ½ e^{−πi/3} exp(−t³/3 + z e^{2πi/3} t)`. -/
private theorem neg_cexp_mul_cos_eq (z : ℂ) (t : ℝ) :
    -(cexp (-(t : ℂ) ^ 3 / 3 - z * t / 2) * cos (√3 * z * t / 2 + 2 * π / 3)) =
      1 / 2 * cexp (π * I / 3) * cexp (-(t : ℂ) ^ 3 / 3 + z * cexp (-(2 * π * I / 3)) * t) +
        1 / 2 * cexp (-(π * I / 3)) * cexp (-(t : ℂ) ^ 3 / 3 + z * cexp (2 * π * I / 3) * t) := by
  set A : ℂ := -(t : ℂ) ^ 3 / 3 - z * t / 2
  set x : ℂ := √3 * z * t / 2 + 2 * π / 3
  have h₁ : cexp (π * I / 3) * cexp (-(t : ℂ) ^ 3 / 3 + z * cexp (-(2 * π * I / 3)) * t) =
      cexp (π * I) * (cexp A * cexp (-x * I)) := by
    simp only [exp_neg_two_pi_mul_I_div_three, ← exp_add]
    congr 1
    ring
  have h₂ : cexp (-(π * I / 3)) * cexp (-(t : ℂ) ^ 3 / 3 + z * cexp (2 * π * I / 3) * t) =
      cexp (-(π * I)) * (cexp A * cexp (x * I)) := by
    simp only [exp_two_pi_mul_I_div_three, ← exp_add]
    congr 1
    ring
  rw [show cos x = (2 * cos x) / 2 by ring, two_cos, mul_assoc (1 / 2 : ℂ) (cexp (π * I / 3)), h₁,
    mul_assoc (1 / 2 : ℂ) (cexp (-(π * I / 3))), h₂, exp_neg, exp_pi_mul_I]
  ring

/-- The integrand `t ↦ exp(−t³/3 − z t/2) cos(√3 z t/2 + 2π/3)` of DLMF 9.12.21 is integrable on
`(0, ∞)` for every complex `z`. -/
theorem _root_.Complex.integrableOn_cexp_neg_cube_div_three_sub_mul_cos (z : ℂ) :
    IntegrableOn (fun t : ℝ => cexp (-(t : ℂ) ^ 3 / 3 - z * t / 2) *
      cos (√3 * z * t / 2 + 2 * π / 3)) (Ioi 0) := by
  have h := (((integrableOn_cexp_neg_cube_div_three_add_mul (z * cexp (-(2 * π * I / 3)))).const_mul
    (1 / 2 * cexp (π * I / 3))).add ((integrableOn_cexp_neg_cube_div_three_add_mul
    (z * cexp (2 * π * I / 3))).const_mul (1 / 2 * cexp (-(π * I / 3))))).neg
  refine IntegrableOn.congr_fun h (fun t _ => ?_) measurableSet_Ioi
  simp only [Pi.neg_apply, Pi.add_apply, ← neg_cexp_mul_cos_eq, neg_neg]

/-- **An absolutely convergent integral for `Gi`** (DLMF 9.12.21):
`Gi(z) = −π⁻¹ ∫₀^∞ exp(−t³/3 − z t/2) cos(√3 z t/2 + 2π/3) dt` for every complex `z`. -/
theorem scorerGi_eq_neg_integral_cexp_mul_cos (z : ℂ) :
    scorerGi z = -(π : ℂ)⁻¹ * ∫ t in Ioi (0 : ℝ),
      cexp (-(t : ℂ) ^ 3 / 3 - z * t / 2) * cos (√3 * z * t / 2 + 2 * π / 3) := by
  rw [scorerGi_eq_scorerHi_rotations, Complex.scorerHi_def, Complex.scorerHi_def, neg_mul,
    ← mul_neg, ← integral_neg, setIntegral_congr_fun measurableSet_Ioi
      (fun t _ => neg_cexp_mul_cos_eq z t),
    integral_add ((integrableOn_cexp_neg_cube_div_three_add_mul _).const_mul _)
      ((integrableOn_cexp_neg_cube_div_three_add_mul _).const_mul _),
    integral_const_mul, integral_const_mul]
  ring

end TauCeti
