/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Airy.Scorer.Basic

import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Complex.HasPrimitives.Basic
import TauCeti.Analysis.SpecialFunctions.Airy.Equation
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Values

/-!
# Variation of parameters and Maclaurin series for the Scorer functions

This file expresses `Gi` and `Hi` by variation of parameters in terms of `Ai`, `Bi` and their
segment integrals `∫₀^z f = ∫₀¹ z f(s z) ds` (DLMF 9.12.4–9.12.5):

`Gi(z) = Bi(z) (1/3 − ∫₀^z Ai) + Ai(z) ∫₀^z Bi`, `Hi(z) = Bi(z) (2/3 + ∫₀^z Ai) − Ai(z) ∫₀^z Bi`.

The right side of the variation formula for `Gi` solves `w′′ = z w − 1/π`, because the Wronskian
of `Ai` and `Bi` is `1/π`; it has the value and derivative of `Gi` at the origin, computed in
`TauCeti.Analysis.SpecialFunctions.Airy.Scorer.Basic`, so it equals `Gi` by uniqueness for Airy's
equation.

Since `Hi` is entire, its Taylor series at the origin converges to it everywhere, which gives the
Maclaurin series of `Hi` and `Hi′` (DLMF 9.12.17–9.12.18). The connection formula
`Gi(z) = ½ e^{πi/3} Hi(z e^{−2πi/3}) + ½ e^{−πi/3} Hi(z e^{2πi/3})` (DLMF 9.12.12) multiplies the
`k`-th term of the series of `Hi` by
`½ e^{πi/3} e^{−2πik/3} + ½ e^{−πi/3} e^{2πik/3} = cos((2k − 1)π/3)`, which gives the Maclaurin
series of `Gi` (DLMF 9.12.15). Its derivative carries the extra chain-rule factors `e^{∓2πi/3}`,
which shift the multiplier of the `k`-th term of the series of `Hi′` to `cos((2k + 1)π/3)` and
give the Maclaurin series of `Gi′` (DLMF 9.12.16).

## Main results

* `TauCeti.scorerGi_eq_airy_mul_integral`, `TauCeti.scorerHi_eq_airy_mul_integral`: variation of
  parameters (DLMF 9.12.4–9.12.5).
* `TauCeti.deriv_scorerGi_eq_airy_mul_integral`, `TauCeti.deriv_scorerHi_eq_airy_mul_integral`:
  the same formulas for `Gi′` and `Hi′`, with `Ai′`, `Bi′` in place of `Ai`, `Bi`, because the
  terms in which an integral is differentiated cancel.
* `TauCeti.hasSum_scorerHi`, `TauCeti.hasSum_deriv_scorerHi`: the Maclaurin series of `Hi` and
  `Hi′` (DLMF 9.12.17–9.12.18).
* `TauCeti.hasSum_scorerGi`, `TauCeti.hasSum_deriv_scorerGi`: the Maclaurin series of `Gi` and
  `Gi′` (DLMF 9.12.15–9.12.16).

## References

* NIST Digital Library of Mathematical Functions, §9.12, <https://dlmf.nist.gov/9.12>.

The variation formulas are adapted from the lean-DLMF project
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Airy/Scorer/Representations.lean`
(`scorerGi_variation`,
`scorerHi_variation`), where `Hi` is defined by its Maclaurin series rather than by the integral
used here. The statements of the Maclaurin series of `Gi` and `Gi′` follow `scorerGiSeries_eq`
and the series of `Gi′` in that same file; they are derived here from the connection formula
9.12.12 instead of the differential equation used there. The variation formulas for `Gi′` and
`Hi′` are adapted from B. Braams, `lean-DLMF`, file `DLMF/Airy/Integrals/Primitives.lean`
(`scorerGiDeriv_variation`, `scorerHiDeriv_variation`).
-/

public section

noncomputable section

open Complex
open scoped Nat Real

namespace TauCeti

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

/-! ### The derivatives of the Scorer functions by variation of parameters -/

/-- **Variation of parameters for `Gi′`**: with the segment integrals
`∫₀^z f = ∫₀¹ z f(s z) ds`, `Gi′(z) = Bi′(z) (1/3 − ∫₀^z Ai) + Ai′(z) ∫₀^z Bi`. -/
theorem deriv_scorerGi_eq_airy_mul_integral (z : ℂ) :
    deriv scorerGi z = deriv airyBi z * (1 / 3 - ∫ s : ℝ in 0..1, z * airyAi (s * z)) +
      deriv airyAi z * ∫ s : ℝ in 0..1, z * airyBi (s * z) := by
  have h := ((differentiable_airyBi z).hasDerivAt.mul
    ((differentiable_airyAi.hasDerivAt_integral_mul_comp_mul z).const_sub (1 / 3))).add
    ((differentiable_airyAi z).hasDerivAt.mul
      (differentiable_airyBi.hasDerivAt_integral_mul_comp_mul z))
  rw [funext scorerGi_eq_airy_mul_integral]
  refine h.deriv.trans ?_
  ring

/-- **Variation of parameters for `Hi′`**: with the segment integrals
`∫₀^z f = ∫₀¹ z f(s z) ds`, `Hi′(z) = Bi′(z) (2/3 + ∫₀^z Ai) − Ai′(z) ∫₀^z Bi`. -/
theorem deriv_scorerHi_eq_airy_mul_integral (z : ℂ) :
    deriv scorerHi z = deriv airyBi z * (2 / 3 + ∫ s : ℝ in 0..1, z * airyAi (s * z)) -
      deriv airyAi z * ∫ s : ℝ in 0..1, z * airyBi (s * z) := by
  linear_combination deriv_scorerGi z - deriv_scorerGi_eq_airy_mul_integral z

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
  -- The moment formula uses the natural index k + 1; normalize its cast inside Gamma,
  -- where ring normalization of the surrounding coefficient cannot reach it.
  rw [← e, show (((k + 1 : ℕ) : ℂ) + 1) / 3 = ((k : ℂ) + 2) / 3 by push_cast; ring]
  ring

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
  rw [← Nat.half_exp_mul_pow_add_half_exp_mul_pow k, ← mul_assoc _ z, ← mul_assoc _ z, mul_pow,
    mul_pow]
  ring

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
  -- The chain-rule factor raises the power of each rotation to `k + 1`.
  have hcos : (Real.cos ((2 * k + 1) * π / 3) : ℂ) = Real.cos ((2 * (k + 1 : ℕ) - 1) * π / 3) := by
    push_cast
    ring_nf
  rw [hcos, ← Nat.half_exp_mul_pow_add_half_exp_mul_pow (k + 1), ← mul_assoc _ z, ← mul_assoc _ z,
    mul_pow, mul_pow]
  ring

end TauCeti
