/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.SpecialFunctions.Gamma.MellinBarnes.Basic

/-!
# Mellin transforms of `(1 + t²)^(-a)`

Euler's Beta integral of the second kind, `∫₀^∞ u^(s-1) (1 + u)^(-a) du = Γ(s) Γ(a - s) / Γ(a)`
for `0 < Re s < Re a` (`Complex.hasMellin_one_add_cpow_neg`), becomes under the substitution
`u = t²`

`∫₀^∞ t^(s-1) (1 + t²)^(-a) dt = Γ(s/2) Γ(a - s/2) / (2 Γ(a))` for `0 < Re s < 2 Re a`.

At `a = 1` Euler's reflection formula gives `∫₀^∞ t^(s-1) / (1 + t²) dt = π / (2 sin (π s / 2))`
for `0 < Re s < 2`, the complex form of `TauCeti.integral_rpow_div_one_add_sq`. All powers are
principal powers of positive real bases.

## Main results

* `Complex.hasMellin_one_add_sq_cpow_neg`: the Mellin transform of `(1 + t²)^(-a)`.
* `Complex.integrableOn_cpow_mul_inv_one_add_sq`, `Complex.integral_cpow_mul_inv_one_add_sq`:
  the integrability and the value of `∫₀^∞ t^(s-1) / (1 + t²) dt`.
-/

public section

open MeasureTheory Set

open scoped Real

namespace Complex

/-- **The Mellin transform of `(1 + t²)^(-a)`**: for `0 < Re s < 2 Re a` it converges at `s`, with
value `Γ(s/2) Γ(a - s/2) / (2 Γ(a))`. -/
theorem hasMellin_one_add_sq_cpow_neg {s a : ℂ} (hs : 0 < s.re) (hsa : s.re < 2 * a.re) :
    HasMellin (fun t : ℝ ↦ (1 + (t : ℂ) ^ 2) ^ (-a)) s
      (Gamma (s / 2) * Gamma (a - s / 2) / (2 * Gamma a)) := by
  have h := hasMellin_one_add_cpow_neg (s := s / 2) (a := a)
    (by simp only [div_ofNat_re]; linarith) (by simp only [div_ofNat_re]; linarith)
  have hf : (fun t : ℝ ↦ (1 + (t : ℂ) ^ 2) ^ (-a)) =
      fun t : ℝ ↦ (1 + ((t ^ (2 : ℝ) : ℝ) : ℂ)) ^ (-a) := by
    funext t
    rw [Real.rpow_two, ofReal_pow]
  have h2 : s / ((2 : ℝ) : ℂ) = s / 2 := by norm_num
  rw [hf]
  refine ⟨(MellinConvergent.comp_rpow two_ne_zero).2 (h2 ▸ h.1), ?_⟩
  have hm := mellin_comp_rpow (fun u : ℝ ↦ (1 + (u : ℂ)) ^ (-a)) s 2
  rw [hm, h2, h.2, abs_two, ← ofReal_ofNat, ← coe_smul, smul_eq_mul]
  push_cast
  ring

/-- For `0 < Re s < 2`, `t ↦ t^(s-1) / (1 + t²)` is integrable on `(0, ∞)`. -/
theorem integrableOn_cpow_mul_inv_one_add_sq {s : ℂ} (hs : 0 < s.re) (hs2 : s.re < 2) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * (1 + (t : ℂ) ^ 2)⁻¹) (Ioi 0) := by
  simpa [MellinConvergent, cpow_neg_one] using
    (hasMellin_one_add_sq_cpow_neg (a := 1) hs (by simpa using hs2)).1

/-- For `0 < Re s < 2`, `∫₀^∞ t^(s-1) / (1 + t²) dt = π / (2 sin (π s / 2))`. -/
theorem integral_cpow_mul_inv_one_add_sq {s : ℂ} (hs : 0 < s.re) (hs2 : s.re < 2) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * (1 + (t : ℂ) ^ 2)⁻¹ = π / (2 * sin (π * s / 2)) := by
  have h := (hasMellin_one_add_sq_cpow_neg (a := 1) hs (by simpa using hs2)).2
  simp only [mellin, smul_eq_mul, cpow_neg_one, Gamma_one, mul_one] at h
  rw [h, Gamma_mul_Gamma_one_sub, mul_div_assoc]
  ring

end Complex
