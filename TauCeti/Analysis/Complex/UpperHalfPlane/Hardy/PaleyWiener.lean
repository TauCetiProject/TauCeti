/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Hardy.Basic
public import TauCeti.Analysis.Fourier.PaleyWiener
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Paley–Wiener functions in the Hardy space of the upper half-plane

For `t ≥ 0`, a density `φ ∈ L²(-t, t)` and its Paley–Wiener function
`F(z) = ∫_{-t}^{t} φ(s) e^{isz} ds` (`TauCeti.paleyWienerFunction`), the function `e^{itz} F(z)`
lies in `H²(ℂ₊)` with `‖e^{itz} F‖_{H²} ≤ √(2π) ‖φ‖₂`.

On the line `Im z = y > 0`, `e^{itz} F(z)` is `e^{itx}` times the Paley–Wiener function of the
damped density `φ(s) e^{-(s + t) y}` (`TauCeti.cexp_mul_paleyWienerFunction_add_mul_I`). Its
`L²(ℝ)` norm is therefore `√(2π)` times the `L²(-t, t)` norm of the damped density by Parseval's
identity (`TauCeti.integral_norm_paleyWienerFunction_sq`), and the damping factor is at most `1`
on `(-t, t]`.

## Main results

* `TauCeti.upperHalfPlaneHardyNorm_cexp_mul_paleyWienerFunction_le`:
  `‖e^{itz} F‖_{H²} ≤ √(2π ∫_{-t}^{t} |φ|²)`.
* `TauCeti.memUpperHalfPlaneHardy_cexp_mul_paleyWienerFunction`: `e^{itz} F ∈ H²(ℂ₊)`.
-/

public section

noncomputable section

open Complex MeasureTheory Set
open scoped Real ENNReal

namespace TauCeti

variable {t : ℝ} {φ : ℝ → ℂ}

/-- On the line `Im z = y`, `e^{itz} F(z)` is `e^{itx}` times the Paley–Wiener function of the
damped density `φ(s) e^{-(s + t) y}`. -/
theorem cexp_mul_paleyWienerFunction_add_mul_I (t : ℝ) (φ : ℝ → ℂ) (x y : ℝ) :
    cexp (I * t * (x + y * I)) * paleyWienerFunction t φ (x + y * I) =
      cexp (I * t * x) *
        paleyWienerFunction t (fun s ↦ φ s * (Real.exp (-((s + t) * y)) : ℂ)) x := by
  simp only [paleyWienerFunction_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [ofReal_exp]
  rw [show cexp (I * t * (x + y * I)) * (φ s * cexp (I * s * (x + y * I))) =
      φ s * cexp (I * t * (x + y * I) + I * s * (x + y * I)) by rw [Complex.exp_add]; ring,
    show cexp (I * t * x) * (φ s * cexp (((-((s + t) * y) : ℝ) : ℂ)) * cexp (I * s * x)) =
      φ s * cexp (I * t * x + ((-((s + t) * y) : ℝ) : ℂ) + I * s * x) by
        rw [Complex.exp_add, Complex.exp_add]; ring]
  congr 2
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-- The `L²` norm of a square-integrable function on `ℝ` is the square root of `∫ |g|²`. -/
private theorem eLpNorm_two_eq_ofReal_sqrt {g : ℝ → ℂ} (hg : MemLp g 2) :
    eLpNorm g 2 = ENNReal.ofReal √(∫ x, ‖g x‖ ^ 2) := by
  rw [hg.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, Real.sqrt_eq_rpow]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_div]

/-- **`e^{itz} F` in the Hardy space, norm bound.** For `t ≥ 0` and `φ ∈ L²(-t, t)` with
Paley–Wiener function `F`, `‖e^{itz} F‖_{H²} ≤ √(2π ∫_{-t}^{t} |φ|²)`. -/
theorem upperHalfPlaneHardyNorm_cexp_mul_paleyWienerFunction_le (ht : 0 ≤ t)
    (hφ : MemLp φ 2 (volume.restrict (Ioc (-t) t))) :
    upperHalfPlaneHardyNorm 2 (fun z ↦ cexp (I * t * z) * paleyWienerFunction t φ z) ≤
      ENNReal.ofReal √(2 * π * ∫ s in -t..t, ‖φ s‖ ^ 2) := by
  refine upperHalfPlaneHardyNorm_le_iff.2 fun y hy ↦ ?_
  set ψ : ℝ → ℂ := fun s ↦ φ s * (Real.exp (-((s + t) * y)) : ℂ)
  have hle : ∀ s ∈ Ioc (-t) t, ‖ψ s‖ ≤ ‖φ s‖ := fun s hs ↦ by
    rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
    have : 0 < s + t := by linarith [hs.1]
    nlinarith
  have hψ : MemLp ψ 2 (volume.restrict (Ioc (-t) t)) :=
    hφ.of_le (hφ.aestronglyMeasurable.mul (by fun_prop : Continuous fun s : ℝ ↦
        ((Real.exp (-((s + t) * y)) : ℝ) : ℂ)).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioc).mono hle)
  have hline : eLpNorm (fun x : ℝ ↦ cexp (I * t * (x + y * I)) *
      paleyWienerFunction t φ (x + y * I)) 2 = eLpNorm (fun x : ℝ ↦ paleyWienerFunction t ψ x) 2 :=
    eLpNorm_congr_norm_ae (((by fun_prop : Continuous fun x : ℝ ↦ cexp (I * t * (x + y * I))).mul
      ((differentiable_paleyWienerFunction t φ).continuous.comp
        (by fun_prop : Continuous fun x : ℝ ↦ (x : ℂ) + y * I))).aestronglyMeasurable)
      (memLp_paleyWienerFunction ht hψ).aestronglyMeasurable (.of_forall fun x ↦ by
      rw [cexp_mul_paleyWienerFunction_add_mul_I, norm_mul,
        show I * t * x = ((t * x : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I,
        one_mul])
  rw [hline, eLpNorm_two_eq_ofReal_sqrt (memLp_paleyWienerFunction ht hψ),
    integral_norm_paleyWienerFunction_sq ht hψ]
  gcongr
  have hφ2 := (memLp_two_iff_integrable_sq_norm hφ.aestronglyMeasurable).1 hφ
  have hψ2 := (memLp_two_iff_integrable_sq_norm hψ.aestronglyMeasurable).1 hψ
  rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith)]
  refine integral_mono_ae hψ2 hφ2 ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
  exact pow_le_pow_left₀ (norm_nonneg _) (hle s hs) 2

/-- **`e^{itz} F ∈ H²(ℂ₊)`** for the Paley–Wiener function `F` of a density `φ ∈ L²(-t, t)`,
`t ≥ 0`. -/
theorem memUpperHalfPlaneHardy_cexp_mul_paleyWienerFunction (ht : 0 ≤ t)
    (hφ : MemLp φ 2 (volume.restrict (Ioc (-t) t))) :
    MemUpperHalfPlaneHardy 2 (fun z ↦ cexp (I * t * z) * paleyWienerFunction t φ z) :=
  (memUpperHalfPlaneHardy_iff _ _).2
    ⟨((differentiable_id.const_mul (I * t)).cexp.mul
      (differentiable_paleyWienerFunction t φ)).differentiableOn,
    (upperHalfPlaneHardyNorm_cexp_mul_paleyWienerFunction_le ht hφ).trans_lt ENNReal.ofReal_lt_top⟩

end TauCeti
