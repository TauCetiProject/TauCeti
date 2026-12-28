/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95@gmail.com
-/
module

public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Summable
public import TauCeti.NumberTheory.ModularForms.QExpansion.SeriesDerivative
public import TauCeti.RingTheory.PowerSeries.EvalAt

/-!
# The formal q-expansion of E₂

This file records the formal power series whose coefficients are the q-expansion of the analytic
Eisenstein series `E₂`, and the analytic value of its product with a `q`-series converging on `ℍ`
(`TauCeti.hasSum_formalE2_mul`).
-/

public noncomputable section

open scoped ArithmeticFunction.sigma
open PowerSeries

namespace TauCeti

/-- The formal `E₂` series `1 - 24 ∑ σ₁(n)Xⁿ`. -/
noncomputable def formalE2 : ℂ⟦X⟧ :=
  PowerSeries.mk fun n ↦ if n = 0 then 1 else -24 * (σ 1 n : ℂ)

/-- The constant coefficient of the formal `E₂` series is one. -/
@[simp]
theorem coeff_zero_formalE2 : coeff 0 formalE2 = 1 := by
  simp [formalE2]

/-- Every positive coefficient of `formalE2` is the corresponding divisor sum times `-24`. -/
@[simp]
theorem coeff_succ_formalE2 (n : ℕ) : coeff (n + 1) formalE2 = -24 * (σ 1 (n + 1) : ℂ) := by
  simp [formalE2]

/-- The formal series `formalE2` is the coefficient series of Mathlib's analytic `E2`. -/
theorem hasSum_formalE2 (z : UpperHalfPlane) :
    HasSum (fun n : ℕ ↦ coeff n formalE2 •
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z : ℂ)) ^ n) (EisensteinSeries.E2 z) := by
  simpa [formalE2] using EisensteinSeries.hasSum_qExpansion_E2 (z := z)

/-- If a `q`-series `∑ cₙ qⁿ` converges at every point of `ℍ`, then the coefficients of
`formalE2 * P` form a `q`-series summing to `E₂ τ * ∑ cₙ qⁿ`. -/
theorem hasSum_formalE2_mul (P : ℂ⟦X⟧)
    (hP : ∀ τ : UpperHalfPlane, Summable fun n ↦ coeff n P * Function.Periodic.qParam 1 τ ^ n)
    (τ : UpperHalfPlane) :
    HasSum (fun n ↦ coeff n (formalE2 * P) * Function.Periodic.qParam 1 τ ^ n)
      (EisensteinSeries.E2 τ * ∑' n, coeff n P * Function.Periodic.qParam 1 τ ^ n) := by
  have hE2 (τ : UpperHalfPlane) : HasSum
      (fun n ↦ coeff n formalE2 * Function.Periodic.qParam 1 τ ^ n) (EisensteinSeries.E2 τ) := by
    simpa [Function.Periodic.qParam] using hasSum_formalE2 τ
  have hE2n : Summable fun n ↦ ‖coeff n formalE2 • Function.Periodic.qParam 1 τ ^ n‖ := by
    simpa using UpperHalfPlane.summable_norm_mul_qParam_pow_of_summable one_pos
      (fun τ ↦ (hE2 τ).summable) τ
  have hPn : Summable fun n ↦ ‖coeff n P • Function.Periodic.qParam 1 τ ^ n‖ := by
    simpa using UpperHalfPlane.summable_norm_mul_qParam_pow_of_summable one_pos hP τ
  have h := hasSum_evalAt_of_summable_norm (R := ℂ) (A := ℂ)
    (summable_norm_coeff_mul_smul_pow hE2n hPn)
  rw [evalAt_mul_of_summable_norm hE2n hPn, evalAt_def, evalAt_def] at h
  simp_rw [smul_eq_mul] at h
  rwa [(hE2 τ).tsum_eq] at h

end TauCeti
