/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.DedekindEta
public import TauCeti.NumberTheory.ModularForms.Petersson.Discriminant
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic

/-!
# The logarithmic period

For `τ` in the upper half-plane, the logarithmic period of the lattice `ℤ τ + ℤ` is
`log (4 π Im τ |η(τ)|⁴)`, with `η` the Dedekind eta function. It determines the constant term
`π (2 γ + log π - logPeriod τ)` of Kronecker's first limit formula
(`UpperHalfPlane.tendsto_epsteinZeta_sub`), with `γ` the Euler–Mascheroni constant.

## Main definitions and results

* `UpperHalfPlane.logPeriod`: the logarithmic period `log (4 π Im τ |η(τ)|⁴)`.
* `UpperHalfPlane.logPeriod_eq_log_tprod`: its expression through the Euler product of `η`.
* `UpperHalfPlane.logPeriod_eq_log_discriminantPeterssonMetric`: its expression
  `log (4 π) + log φ(τ) / 6` through the Petersson metric `φ(τ) = ‖Δ(τ)‖ (Im τ)⁶` of the
  discriminant `Δ = η²⁴`.
* `UpperHalfPlane.logPeriod_smul`: it is invariant under `SL(2, ℤ)`, so it only depends on the
  homothety class of the lattice `ℤ τ + ℤ`.
-/

public section

noncomputable section

open Complex Real
open ModularForm hiding eta
open scoped ModularForm MatrixGroups

namespace UpperHalfPlane

/-- The **logarithmic period** `log (4 π Im τ |η(τ)|⁴)` of the lattice `ℤ τ + ℤ`. For a lattice
`Λ = ℤ τ + ℤ` it equals `log (area (ℂ / Λ) / π) + log |Δ(Λ)| / 6`, where `Δ(Λ) = g₂³ - 27 g₃²` is
the discriminant of the Weierstrass curve of `Λ` (`UpperHalfPlane.logPeriod_eq_of_lattice_eq`),
and it only depends on the homothety class of `Λ` (`UpperHalfPlane.logPeriod_smul`). -/
def logPeriod (τ : ℍ) : ℝ :=
  Real.log (4 * π * τ.im * ‖η (τ : ℂ)‖ ^ 4)

/-- The defining formula of `UpperHalfPlane.logPeriod`. -/
theorem logPeriod_def (τ : ℍ) : logPeriod τ = Real.log (4 * π * τ.im * ‖η (τ : ℂ)‖ ^ 4) :=
  (rfl)

/-- The logarithmic period through the Euler product of `η`:
`logPeriod τ = log (4 π) + log (Im τ) - π Im τ / 3 + 4 log |∏ (1 - qⁿ)|`, `q = e^{2 π i τ}`. -/
theorem logPeriod_eq_log_tprod (τ : ℍ) :
    logPeriod τ = Real.log (4 * π) + Real.log τ.im - π * τ.im / 3 +
      4 * Real.log ‖∏' n : ℕ, (1 - eta_q n (τ : ℂ))‖ := by
  have hP : ∏' n : ℕ, (1 - eta_q n (τ : ℂ)) ≠ 0 := eta_tprod_ne_zero τ.im_pos
  have hq : ‖cexp (2 * π * Complex.I * (τ : ℂ) / 24)‖ ^ 4 = Real.exp (-(π * τ.im / 3)) := by
    rw [norm_exp, ← Real.exp_natCast_mul]
    congr 1
    simp only [div_ofNat_re, mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_im, Complex.I_re,
      Complex.I_im, coe_re, coe_im]
    ring
  have hη : η (τ : ℂ) =
      cexp (2 * π * Complex.I * (τ : ℂ) / 24) * ∏' n : ℕ, (1 - eta_q n (τ : ℂ)) := by
    simp [TauCeti.ModularForm.eta_eq_exp_mul_tprod, eta_q_eq_pow]
  have := norm_pos_iff.mpr hP
  have := τ.im_pos
  rw [logPeriod, hη, norm_mul, mul_pow, hq, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (Real.exp_pos _).ne' (by positivity),
    Real.log_exp, Real.log_pow]
  push_cast
  ring

/-- The logarithmic period through the Petersson metric `φ(τ) = ‖Δ(τ)‖ (Im τ)⁶` of the modular
discriminant `Δ = η²⁴`: `logPeriod τ = log (4 π) + log φ(τ) / 6`. -/
theorem logPeriod_eq_log_discriminantPeterssonMetric (τ : ℍ) :
    logPeriod τ = Real.log (4 * π) + Real.log τ.discriminantPeterssonMetric / 6 := by
  have := τ.im_pos
  have := norm_pos_iff.mpr (ModularForm.eta_ne_zero τ.im_pos)
  have hφ : τ.discriminantPeterssonMetric = (τ.im * ‖η (τ : ℂ)‖ ^ 4) ^ 6 := by
    rw [discriminantPeterssonMetric_def, ModularForm.discriminant, norm_pow]
    ring
  rw [logPeriod, hφ, Real.log_pow, mul_assoc, Real.log_mul (by positivity) (by positivity)]
  push_cast
  ring

/-- The logarithmic period is invariant under `SL(2, ℤ)`: replacing `τ` by `γ τ` replaces the
lattice `ℤ τ + ℤ` by a homothetic one. It follows from the invariance of the Petersson metric of
the discriminant (`UpperHalfPlane.discriminantPeterssonMetric_smul`). -/
theorem logPeriod_smul (γ : SL(2, ℤ)) (τ : ℍ) : logPeriod (γ • τ) = logPeriod τ := by
  rw [logPeriod_eq_log_discriminantPeterssonMetric, logPeriod_eq_log_discriminantPeterssonMetric,
    discriminantPeterssonMetric_smul]

end UpperHalfPlane
