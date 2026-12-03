/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Airy.Scorer

import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Complex.HasPrimitives.Basic
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Airy.Equation
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Values of the Scorer functions, variation of parameters and Maclaurin series

This file computes the values of the Scorer functions `Hi` and `Gi` and of their derivatives at
the origin (DLMF 9.12.6–9.12.7),

`Gi(0) = Hi(0)/2 = Bi(0)/3 = 1/(3^{7/6} Γ(2/3))` and
`Gi′(0) = Hi′(0)/2 = Bi′(0)/3 = 1/(3^{5/6} Γ(1/3))`,

and expresses `Gi` and `Hi` by variation of parameters in terms of `Ai`, `Bi` and their
segment integrals `∫₀^z f = ∫₀¹ z f(s z) ds` (DLMF 9.12.4–9.12.5):

`Gi(z) = Bi(z) (1/3 − ∫₀^z Ai) + Ai(z) ∫₀^z Bi`, `Hi(z) = Bi(z) (2/3 + ∫₀^z Ai) − Ai(z) ∫₀^z Bi`.

The values at the origin follow from the Gamma values `Hi⁽ⁿ⁾(0) = 3^{(n−2)/3} Γ((n+1)/3)/π` and
the reflection formula `Γ(1/3) Γ(2/3) = 2π/√3`. The right side of the variation formula for `Gi`
solves `w′′ = z w − 1/π`, because the Wronskian of `Ai` and `Bi` is `1/π`; it has the value and
derivative of `Gi` at the origin, so it equals `Gi` by uniqueness for Airy's equation.

Since `Hi` is entire, its Taylor series at the origin converges to it everywhere, which gives the
Maclaurin series of `Hi` and `Hi′` (DLMF 9.12.17–9.12.18).

## Main results

* `TauCeti.deriv_scorerHi_zero`: `Hi′(0) = 3^{−1/3} Γ(2/3)/π`; `TauCeti.deriv_scorerGi`:
  `Gi′ = Bi′ − Hi′`.
* `TauCeti.scorerHi_zero_eq_two_div_three_mul_airyBi_zero`,
  `TauCeti.deriv_scorerHi_zero_eq_two_div_three_mul_deriv_airyBi_zero`: `Hi(0) = (2/3) Bi(0)` and
  `Hi′(0) = (2/3) Bi′(0)`.
* `TauCeti.scorerGi_zero_eq_scorerHi_zero_div_two`,
  `TauCeti.scorerGi_zero_eq_airyBi_zero_div_three`, `TauCeti.scorerGi_zero`: DLMF 9.12.6.
* `TauCeti.deriv_scorerGi_zero_eq_deriv_scorerHi_zero_div_two`,
  `TauCeti.deriv_scorerGi_zero_eq_deriv_airyBi_zero_div_three`, `TauCeti.deriv_scorerGi_zero`:
  DLMF 9.12.7.
* `TauCeti.scorerGi_eq_airy_mul_integral`, `TauCeti.scorerHi_eq_airy_mul_integral`: variation of
  parameters (DLMF 9.12.4–9.12.5).
* `TauCeti.hasSum_scorerHi`, `TauCeti.hasSum_deriv_scorerHi`: the Maclaurin series of `Hi` and
  `Hi′` (DLMF 9.12.17–9.12.18).

## References

* NIST Digital Library of Mathematical Functions, §9.12, <https://dlmf.nist.gov/9.12>.

The values at the origin and the variation formulas are adapted from the lean-DLMF project
(<https://github.com/bjbraams/lean-DLMF>), files `DLMF/Airy/Basic/Scorer.lean` (`scorer_zero`,
`scorerDeriv_zero`) and `DLMF/Airy/Scorer/Representations.lean` (`scorerGi_variation`,
`scorerHi_variation`), where `Hi` is defined by its Maclaurin series rather than by the integral
used here.
-/

public section

noncomputable section

open Complex
open scoped Nat Real

namespace TauCeti

/-! ### Values at the origin -/

/-- The derivative of `Hi` at the origin: `Hi′(0) = 3^{−1/3} Γ(2/3)/π`. -/
@[simp]
theorem deriv_scorerHi_zero : deriv scorerHi 0 = (3 : ℂ) ^ (-1 / 3 : ℂ) * Gamma (2 / 3) / π := by
  rw [← Function.iterate_one deriv, Nat.iterate_deriv_scorerHi_zero]
  norm_num

/-- `Hi(0) = (2/3) Bi(0)`. -/
theorem scorerHi_zero_eq_two_div_three_mul_airyBi_zero : scorerHi 0 = 2 / 3 * airyBi 0 := by
  have h2 : Gamma (2 / 3 : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hs0 : (3 : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := by simp
  have e : (3 : ℂ) ^ (-2 / 3 : ℂ) * 3 = (3 : ℂ) ^ (1 / 2 : ℂ) * (3 : ℂ) ^ (-1 / 6 : ℂ) := by
    rw [← cpow_add _ _ three_ne_zero, show (3 : ℂ) ^ (-2 / 3 : ℂ) * 3 =
      (3 : ℂ) ^ (-2 / 3 : ℂ) * (3 : ℂ) ^ (1 : ℂ) by rw [cpow_one], ← cpow_add _ _ three_ne_zero]
    norm_num
  have hG : Gamma (1 / 3 : ℂ) * Gamma (2 / 3) * (3 : ℂ) ^ (1 / 2 : ℂ) = 2 * π := by
    have h30 : (Real.sqrt 3 : ℂ) ≠ 0 := by simp
    rw [Complex.Gamma_one_third_mul_Gamma_two_thirds, ofNat_cpow_one_half]
    field_simp
  rw [scorerHi_zero, airyBi_zero]
  generalize (3 : ℂ) ^ (-2 / 3 : ℂ) = a, (3 : ℂ) ^ (1 / 2 : ℂ) = b, (3 : ℂ) ^ (-1 / 6 : ℂ) = c
    at e hs0 hG ⊢
  rw [show Gamma (1 / 3 : ℂ) = 2 * π / (b * Gamma (2 / 3)) by
    rw [eq_div_iff (mul_ne_zero hs0 h2)]; linear_combination hG]
  field_simp
  linear_combination e

/-- `Hi′(0) = (2/3) Bi′(0)`. -/
theorem deriv_scorerHi_zero_eq_two_div_three_mul_deriv_airyBi_zero :
    deriv scorerHi 0 = 2 / 3 * deriv airyBi 0 := by
  have h1 : Gamma (1 / 3 : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hs0 : (3 : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := by simp
  have hG : Gamma (1 / 3 : ℂ) * Gamma (2 / 3) * (3 : ℂ) ^ (1 / 2 : ℂ) = 2 * π := by
    have h30 : (Real.sqrt 3 : ℂ) ≠ 0 := by simp
    rw [Complex.Gamma_one_third_mul_Gamma_two_thirds, ofNat_cpow_one_half]
    field_simp
  have e : (3 : ℂ) ^ (-1 / 3 : ℂ) * 3 = (3 : ℂ) ^ (1 / 2 : ℂ) * (3 : ℂ) ^ (1 / 6 : ℂ) := by
    rw [← cpow_add _ _ three_ne_zero, show (3 : ℂ) ^ (-1 / 3 : ℂ) * 3 =
      (3 : ℂ) ^ (-1 / 3 : ℂ) * (3 : ℂ) ^ (1 : ℂ) by rw [cpow_one], ← cpow_add _ _ three_ne_zero]
    norm_num
  rw [deriv_scorerHi_zero, deriv_airyBi_zero]
  generalize (3 : ℂ) ^ (-1 / 3 : ℂ) = a, (3 : ℂ) ^ (1 / 2 : ℂ) = b, (3 : ℂ) ^ (1 / 6 : ℂ) = c
    at e hs0 hG ⊢
  rw [show Gamma (2 / 3 : ℂ) = 2 * π / (b * Gamma (1 / 3)) by
    rw [eq_div_iff (mul_ne_zero hs0 h1)]; linear_combination hG]
  field_simp
  linear_combination e

/-- `Gi(0) = Hi(0)/2` (DLMF 9.12.6). -/
theorem scorerGi_zero_eq_scorerHi_zero_div_two : scorerGi 0 = scorerHi 0 / 2 := by
  rw [Complex.scorerGi_def, scorerHi_zero_eq_two_div_three_mul_airyBi_zero]
  ring

/-- `Gi(0) = Bi(0)/3` (DLMF 9.12.6). -/
theorem scorerGi_zero_eq_airyBi_zero_div_three : scorerGi 0 = airyBi 0 / 3 := by
  rw [Complex.scorerGi_def, scorerHi_zero_eq_two_div_three_mul_airyBi_zero]
  ring

/-- `Gi(0) = 1/(3^{7/6} Γ(2/3))` (DLMF 9.12.6). -/
@[simp]
theorem scorerGi_zero : scorerGi 0 = ((3 : ℂ) ^ (7 / 6 : ℂ) * Gamma (2 / 3))⁻¹ := by
  have e : (3 : ℂ) ^ (-1 / 6 : ℂ) / 3 = ((3 : ℂ) ^ (7 / 6 : ℂ))⁻¹ := by
    rw [← cpow_neg, div_eq_mul_inv, ← cpow_neg_one, ← cpow_add _ _ three_ne_zero]
    norm_num
  rw [scorerGi_zero_eq_airyBi_zero_div_three, airyBi_zero, mul_inv, ← e]
  ring

/-- The derivative of `Gi = Bi − Hi` is `Gi′(z) = Bi′(z) − Hi′(z)`. -/
theorem deriv_scorerGi (z : ℂ) : deriv scorerGi z = deriv airyBi z - deriv scorerHi z := by
  have hGi : scorerGi = airyBi - scorerHi :=
    funext fun y => by simpa only [Pi.sub_apply] using Complex.scorerGi_def y
  rw [hGi]
  exact deriv_sub (differentiable_airyBi z) (differentiable_scorerHi z)

/-- `Gi′(0) = Hi′(0)/2` (DLMF 9.12.7). -/
theorem deriv_scorerGi_zero_eq_deriv_scorerHi_zero_div_two :
    deriv scorerGi 0 = deriv scorerHi 0 / 2 := by
  rw [deriv_scorerGi, deriv_scorerHi_zero_eq_two_div_three_mul_deriv_airyBi_zero]
  ring

/-- `Gi′(0) = Bi′(0)/3` (DLMF 9.12.7). -/
theorem deriv_scorerGi_zero_eq_deriv_airyBi_zero_div_three :
    deriv scorerGi 0 = deriv airyBi 0 / 3 := by
  rw [deriv_scorerGi, deriv_scorerHi_zero_eq_two_div_three_mul_deriv_airyBi_zero]
  ring

/-- `Gi′(0) = 1/(3^{5/6} Γ(1/3))` (DLMF 9.12.7). -/
@[simp]
theorem deriv_scorerGi_zero : deriv scorerGi 0 = ((3 : ℂ) ^ (5 / 6 : ℂ) * Gamma (1 / 3))⁻¹ := by
  have e : (3 : ℂ) ^ (1 / 6 : ℂ) / 3 = ((3 : ℂ) ^ (5 / 6 : ℂ))⁻¹ := by
    rw [← cpow_neg, div_eq_mul_inv, ← cpow_neg_one, ← cpow_add _ _ three_ne_zero]
    norm_num
  rw [deriv_scorerGi_zero_eq_deriv_airyBi_zero_div_three, deriv_airyBi_zero, mul_inv, ← e]
  ring

/-! ### Variation of parameters -/

/-- **Variation of parameters for `Gi`** (DLMF 9.12.4): with the segment integrals
`∫₀^z f = ∫₀¹ z f(s z) ds`, `Gi(z) = Bi(z) (1/3 − ∫₀^z Ai) + Ai(z) ∫₀^z Bi`. -/
theorem scorerGi_eq_airy_mul_integral (z : ℂ) :
    scorerGi z = airyBi z * (1 / 3 - ∫ s : ℝ in 0..1, z * airyAi (s * z)) +
      airyAi z * ∫ s : ℝ in 0..1, z * airyBi (s * z) := by
  set PA : ℂ → ℂ := fun w => ∫ s : ℝ in 0..1, w * airyAi (s * w)
  set PB : ℂ → ℂ := fun w => ∫ s : ℝ in 0..1, w * airyBi (s * w)
  set R : ℂ → ℂ := fun w => airyBi w * (1 / 3 - PA w) + airyAi w * PB w
  set R1 : ℂ → ℂ := fun w => deriv airyBi w * (1 / 3 - PA w) + deriv airyAi w * PB w
  have hPA (w : ℂ) : HasDerivAt PA (airyAi w) w :=
    differentiable_airyAi.hasDerivAt_integral_mul_comp_mul w
  have hPB (w : ℂ) : HasDerivAt PB (airyBi w) w :=
    differentiable_airyBi.hasDerivAt_integral_mul_comp_mul w
  have hR (w : ℂ) : HasDerivAt R (R1 w) w := by
    convert ((differentiable_airyBi w).hasDerivAt.mul ((hasDerivAt_const w (1 / 3 : ℂ)).sub
      (hPA w))).add ((differentiable_airyAi w).hasDerivAt.mul (hPB w)) using 1
    simp only [R1, Pi.sub_apply]
    ring
  have hR1 (w : ℂ) : HasDerivAt R1 (w * R w - (π : ℂ)⁻¹) w := by
    convert ((hasDerivAt_deriv_of_airy_ode differentiable_airyBi airyBi_ode w).mul
      ((hasDerivAt_const w (1 / 3 : ℂ)).sub (hPA w))).add
      ((hasDerivAt_deriv_of_airy_ode differentiable_airyAi airyAi_ode w).mul (hPB w)) using 1
    simp only [R, Pi.sub_apply]
    linear_combination wronskian_airyAi_airyBi w
  have hRd : Differentiable ℂ R := fun w => (hR w).differentiableAt
  have hR2 (w : ℂ) : deriv^[2] R w = w * R w - (π : ℂ)⁻¹ := by
    rw [Function.iterate_succ_apply, Function.iterate_one, funext fun w => (hR w).deriv,
      (hR1 w).deriv]
  -- `Gi - R` solves Airy's equation with zero initial data.
  have hode (w : ℂ) : deriv^[2] (scorerGi - R) w = w * (scorerGi - R) w := by
    rw [← iteratedDeriv_eq_iterate, iteratedDeriv_sub differentiable_scorerGi.contDiff.contDiffAt
      hRd.contDiff.contDiffAt, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
      Complex.scorerGi_ode, hR2, Pi.sub_apply]
    ring
  have hPA0 : PA 0 = 0 := by simp [PA]
  have hPB0 : PB 0 = 0 := by simp [PB]
  have h := eq_of_airy_ode (differentiable_scorerGi.sub hRd) (differentiable_const 0) hode
    (fun w => by simp) (w := 0) (by
      simp only [Pi.sub_apply, R, hPA0, hPB0, scorerGi_zero_eq_airyBi_zero_div_three]
      ring) (by
      rw [deriv_sub (differentiable_scorerGi 0) (hRd 0), (hR 0).deriv,
        deriv_scorerGi_zero_eq_deriv_airyBi_zero_div_three]
      simp only [R1, hPA0, hPB0, deriv_const]
      ring)
  exact sub_eq_zero.mp (congrFun h z)

/-- **Variation of parameters for `Hi`** (DLMF 9.12.5): with the segment integrals
`∫₀^z f = ∫₀¹ z f(s z) ds`, `Hi(z) = Bi(z) (2/3 + ∫₀^z Ai) − Ai(z) ∫₀^z Bi`. -/
theorem scorerHi_eq_airy_mul_integral (z : ℂ) :
    scorerHi z = airyBi z * (2 / 3 + ∫ s : ℝ in 0..1, z * airyAi (s * z)) -
      airyAi z * ∫ s : ℝ in 0..1, z * airyBi (s * z) := by
  have h := scorerGi_eq_airy_mul_integral z
  rw [Complex.scorerGi_def] at h
  linear_combination -h

/-! ### Maclaurin series -/

/-- The Maclaurin series of `Hi` (DLMF 9.12.17):
`Hi(z) = 3^{−2/3} π⁻¹ ∑ₖ Γ((k + 1)/3) (3^{1/3} z)^k / k!` for every `z`. -/
theorem hasSum_scorerHi (z : ℂ) :
    HasSum (fun k : ℕ => (3 : ℂ) ^ (-(2 / 3 : ℂ)) / π * Gamma ((k + 1) / 3) *
      ((3 : ℂ) ^ (1 / 3 : ℂ) * z) ^ k / k !) (scorerHi z) := by
  convert Complex.hasSum_taylorSeries_of_entire differentiable_scorerHi 0 z using 2 with k
  rw [iteratedDeriv_eq_iterate, Nat.iterate_deriv_scorerHi_zero, mul_pow, ← cpow_nat_mul,
    sub_zero, smul_eq_mul, smul_eq_mul]
  have e : (3 : ℂ) ^ (-(2 / 3 : ℂ)) * (3 : ℂ) ^ ((k : ℂ) * (1 / 3)) =
      (3 : ℂ) ^ (((k : ℂ) - 2) / 3) := by
    rw [← cpow_add _ _ three_ne_zero]
    ring_nf
  rw [← e]
  ring

/-- The Maclaurin series of `Hi′` (DLMF 9.12.18):
`Hi′(z) = 3^{−1/3} π⁻¹ ∑ₖ Γ((k + 2)/3) (3^{1/3} z)^k / k!` for every `z`. -/
theorem hasSum_deriv_scorerHi (z : ℂ) :
    HasSum (fun k : ℕ => (3 : ℂ) ^ (-(1 / 3 : ℂ)) / π * Gamma ((k + 2) / 3) *
      ((3 : ℂ) ^ (1 / 3 : ℂ) * z) ^ k / k !) (deriv scorerHi z) := by
  convert Complex.hasSum_taylorSeries_of_entire differentiable_scorerHi.deriv 0 z using 2 with k
  rw [iteratedDeriv_eq_iterate, ← Function.iterate_succ_apply, Nat.iterate_deriv_scorerHi_zero,
    mul_pow, ← cpow_nat_mul, sub_zero, smul_eq_mul, smul_eq_mul]
  have e : (3 : ℂ) ^ (-(1 / 3 : ℂ)) * (3 : ℂ) ^ ((k : ℂ) * (1 / 3)) =
      (3 : ℂ) ^ ((((k + 1 : ℕ) : ℂ) - 2) / 3) := by
    rw [← cpow_add _ _ three_ne_zero]
    push_cast
    ring_nf
  rw [← e, show (((k + 1 : ℕ) : ℂ) + 1) / 3 = ((k : ℂ) + 2) / 3 by push_cast; ring]
  ring

end TauCeti
