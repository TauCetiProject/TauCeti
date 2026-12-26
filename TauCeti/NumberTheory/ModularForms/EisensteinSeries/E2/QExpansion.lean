/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95@gmail.com
-/
module

public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Summable
public import TauCeti.NumberTheory.ModularForms.QExpansion.SeriesDerivative
public import TauCeti.RingTheory.PowerSeries.EvalAt
import TauCeti.Data.PNat.MulAddFiber

/-!
# The formal q-expansion of E₂

This file records the formal power series whose coefficients are the q-expansion of the analytic
Eisenstein series `E₂`, and the analytic value of its product with a `q`-series converging on `ℍ`
(`TauCeti.hasSum_formalE2_mul`).
-/

public noncomputable section

open Complex Finset UpperHalfPlane
open scoped ArithmeticFunction.sigma BigOperators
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

/-- The native `E₂` expansion at `τ` times an absolutely summable sequence, indexed by pairs. -/
theorem hasSum_formalE2_mul_sequence (τ : ℍ) {f : ℕ → ℂ}
    (hf : Summable fun j ↦ ‖f j‖) :
    HasSum (fun p : ℕ × ℕ ↦ (coeff p.1 formalE2 • cexp (2 * Real.pi * I * τ) ^ p.1) * f p.2)
      (EisensteinSeries.E2 τ * ∑' j, f j) :=
  (hasSum_formalE2 τ).mul hf.of_norm.hasSum
    (summable_mul_of_summable_norm (hasSum_formalE2 τ).summable.norm hf)

/-- Regroup the absolutely convergent product with the `E₂` expansion over the finite fibers
of `(m, j) ↦ h * m + j`. -/
theorem hasSum_formalE2_mul_sequence_fiberwise (h : ℕ+) (τ : ℍ) {f : ℕ → ℂ}
    (hf : Summable fun j ↦ ‖f j‖) :
    HasSum
      (fun t : ℕ ↦ ∑ m : Fin (t / (h : ℕ) + 1),
        (coeff m formalE2 • cexp (2 * Real.pi * I * τ) ^ (m : ℕ)) * f (t - (h : ℕ) * m))
      (EisensteinSeries.E2 τ * ∑' j, f j) := by
  have hfiber := (hasSum_formalE2_mul_sequence τ hf).tsum_fiberwise
    (fun p : ℕ × ℕ ↦ (h : ℕ) * p.1 + p.2)
  convert hfiber using 1
  ext t
  let e : {p : ℕ × ℕ // p ∈ (fun q ↦ (h : ℕ) * q.1 + q.2) ⁻¹' {t}} ≃
      Fin (t / (h : ℕ) + 1) :=
    (Equiv.subtypeEquivRight fun p ↦ by
      simp only [Set.mem_preimage, Set.mem_singleton_iff]).trans (PNat.mulAddFiberEquiv h t)
  let g : ℕ × ℕ → ℂ := fun p ↦ (coeff p.1 formalE2 • cexp (2 * Real.pi * I * τ) ^ p.1) * f p.2
  have hinv (m : Fin (t / (h : ℕ) + 1)) :
      (e.symm m).val = (m.val, t - (h : ℕ) * m) := by
    simpa only [e, Equiv.symm_trans_apply, Equiv.subtypeEquivRight_symm_apply] using
      PNat.mulAddFiberEquiv_symm_apply h t m
  calc
    _ = ∑' m : Fin (t / (h : ℕ) + 1), g (m.val, t - (h : ℕ) * m) := (tsum_fintype _).symm
    _ = ∑' m, g (e.symm m).val := tsum_congr fun m ↦ by rw [hinv]
    _ = _ := e.symm.tsum_eq (fun p ↦ g p.val)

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
