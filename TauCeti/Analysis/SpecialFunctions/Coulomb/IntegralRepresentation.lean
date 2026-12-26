/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Coulomb.Wave
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.EulerIntegral
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.LaplaceIntegral
import TauCeti.Basic.Complex.Basic

/-!
# Integral representations of Coulomb waves

The regular Coulomb wave is Euler's integral over `[0, 1]` (DLMF 33.7.1): for every real `ρ`,

`F_ℓ(η, ρ) = ρ^{ℓ+1} 2^ℓ e^{iρ − πη/2} / |Γ(ℓ + 1 + iη)| ∫₀¹ e^{−2iρt} t^{ℓ+iη} (1 − t)^{ℓ−iη} dt`,

and for `ρ > 0` the incoming wave is a Laplace integral over `(0, ∞)` (DLMF 33.7.2):

`H⁻_ℓ(η, ρ) = e^{−iρ} ρ^{−ℓ} / ((2ℓ + 1)! C_ℓ(η)) ∫₀^∞ e^{−t} t^{ℓ−iη} (t + 2iρ)^{ℓ+iη} dt`.

All non-integer powers are principal powers. The first is Kummer's integral for the regularized
Kummer function with `a = ℓ + 1 + iη`, `b = 2ℓ + 2` at `−2iρ`. The second is the Laplace integral
of Tricomi's function on the slit plane, evaluated at `2iρ` on the imaginary axis, with
`a = ℓ + 1 − iη`, `b = 2ℓ + 2`. In both, the Gamma factors combine through the polar form
`Γ(ℓ + 1 ∓ iη) = |Γ(ℓ + 1 + iη)| e^{∓iσ_ℓ(η)}` of the Coulomb phase shift.

## Main results

* `TauCeti.Gamma_natCast_add_one_sub_mul_I_eq_norm_mul_exp_neg_coulombPhase_mul_I`:
  `Γ(ℓ + 1 − iη) = |Γ(ℓ + 1 + iη)| e^{−iσ_ℓ(η)}`.
* `TauCeti.coulombF_eq_integral`: Euler's integral for `F_ℓ` (DLMF 33.7.1).
* `TauCeti.coulombHMinus_eq_integral`: the Laplace integral for `H⁻_ℓ` (DLMF 33.7.2).

## References

* NIST Digital Library of Mathematical Functions, [§33.7](https://dlmf.nist.gov/33.7),
  equations 33.7.1–33.7.2.
* B. Braams, `lean-DLMF`, file `DLMF/Coulomb/RhoEtaRepresentations.lean`,
  <https://github.com/bjbraams/lean-DLMF>: the proof of 33.7.1 follows it; that of 33.7.2 uses
  the slit-plane Laplace integral of Tricomi's function in place of its rotation of the contour.
-/

public section

noncomputable section

open Complex MeasureTheory Set
open scoped Real Nat ComplexConjugate

namespace TauCeti

/-- The conjugate polar form of DLMF 33.2.10:
`Γ(ℓ + 1 − iη) = |Γ(ℓ + 1 + iη)| e^{−iσ_ℓ(η)}`. -/
theorem Gamma_natCast_add_one_sub_mul_I_eq_norm_mul_exp_neg_coulombPhase_mul_I (ℓ : ℕ) (η : ℝ) :
    Gamma ((ℓ : ℂ) + 1 - η * I) =
      ‖Gamma ((ℓ : ℂ) + 1 + η * I)‖ * exp (-((coulombPhase ℓ η : ℂ) * I)) := by
  have hc : (ℓ : ℂ) + 1 - η * I = conj ((ℓ : ℂ) + 1 + η * I) := by
    simp [conj_ofReal, sub_eq_add_neg]
  rw [hc, Gamma_conj, Gamma_natCast_add_one_add_mul_I_eq_norm_mul_exp_coulombPhase_mul_I, map_mul,
    ← exp_conj]
  simp [conj_ofReal]

/-- **Euler's integral for the regular Coulomb wave** (DLMF 33.7.1): for every real `ρ`,
`F_ℓ(η, ρ) = ρ^{ℓ+1} 2^ℓ e^{iρ − πη/2} / |Γ(ℓ + 1 + iη)| ∫₀¹ e^{−2iρt} t^{ℓ+iη} (1 − t)^{ℓ−iη} dt`,
with principal powers. -/
theorem coulombF_eq_integral (ℓ : ℕ) (η ρ : ℝ) :
    coulombF ℓ η ρ =
      (ρ : ℂ) ^ (ℓ + 1) * 2 ^ ℓ * cexp ((ρ : ℂ) * I - (π * η / 2 : ℝ)) /
          ‖Gamma ((ℓ : ℂ) + 1 + (η : ℂ) * I)‖ *
        ∫ t in (0 : ℝ)..1, cexp (-2 * (ρ : ℂ) * I * t) * (t : ℂ) ^ ((ℓ : ℂ) + (η : ℂ) * I) *
          ((1 - t : ℝ) : ℂ) ^ ((ℓ : ℂ) - (η : ℂ) * I) := by
  set a : ℂ := (ℓ : ℂ) + 1 + η * I with ha
  have hare : 0 < a.re := re_natCast_add_one_add_mul_I_pos ℓ η
  have hab : a.re < (2 * (ℓ : ℂ) + 2).re := by simp [ha]; linarith [(ℓ.cast_nonneg : (0 : ℝ) ≤ ℓ)]
  have hba : 2 * (ℓ : ℂ) + 2 - a = ℓ + 1 - η * I := by rw [ha]; ring
  have hint : ∫ t : ℝ in 0..1, (t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (2 * (ℓ : ℂ) + 2 - a - 1) *
        cexp (-2 * ρ * I * t) =
      ∫ t in (0 : ℝ)..1, cexp (-2 * (ρ : ℂ) * I * t) * (t : ℂ) ^ ((ℓ : ℂ) + (η : ℂ) * I) *
        ((1 - t : ℝ) : ℂ) ^ ((ℓ : ℂ) - (η : ℂ) * I) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [ha, ofReal_sub, ofReal_one]
    ring_nf
  have hΓ : Gamma a ≠ 0 := Gamma_ne_zero_of_re_pos hare
  have hsq : Gamma a * Gamma (2 * (ℓ : ℂ) + 2 - a) = (‖Gamma a‖ : ℂ) ^ 2 := by
    have hc : 2 * (ℓ : ℂ) + 2 - a = conj a := by
      rw [hba, ha]
      simp [conj_ofReal, sub_eq_add_neg]
    rw [hc, Gamma_conj, mul_conj, normSq_eq_norm_sq, ofReal_pow]
  have hn : (‖Gamma a‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hΓ
  rw [coulombF_def, regularizedHGFun_singleton_eq_integral hare hab, hsq, hint, coulombC_def,
    ← ha, sub_eq_add_neg _ ((π * η / 2 : ℝ) : ℂ), exp_add, ← ofReal_neg, ← ofReal_exp]
  have hf : ((2 * ℓ + 1)! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  push_cast
  field_simp

/-- **The Laplace integral for the incoming Coulomb wave** (DLMF 33.7.2): for `ρ > 0`,
`H⁻_ℓ(η, ρ) = e^{−iρ} ρ^{−ℓ} / ((2ℓ + 1)! C_ℓ(η)) ∫₀^∞ e^{−t} t^{ℓ−iη} (t + 2iρ)^{ℓ+iη} dt`,
with principal powers. -/
theorem coulombHMinus_eq_integral (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    coulombHMinus ℓ η ρ =
      cexp (-((ρ : ℂ) * I)) * (ρ : ℂ) ^ (-(ℓ : ℤ)) / (((2 * ℓ + 1)! : ℂ) * coulombC ℓ η) *
        ∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ)) * (t : ℂ) ^ ((ℓ : ℂ) - (η : ℂ) * I) *
          ((t : ℂ) + 2 * (ρ : ℂ) * I) ^ ((ℓ : ℂ) + (η : ℂ) * I) := by
  set a : ℂ := (ℓ : ℂ) + 1 - η * I with ha
  have hare : 0 < a.re := by
    simpa [ha, sub_eq_add_neg] using re_natCast_add_one_add_mul_I_pos ℓ (-η)
  have hz : 2 * (ρ : ℂ) * I ∈ slitPlane := mem_slitPlane_iff.2 (.inr (by simp [hρ.ne']))
  have hκ : 1 / 2 + ((ℓ : ℂ) + 1 / 2) - η * I = a := by rw [ha]; ring
  have hμ : 1 + 2 * ((ℓ : ℂ) + 1 / 2) = 2 * ℓ + 2 := by ring
  have hpow : 1 / 2 + ((ℓ : ℂ) + 1 / 2) = ((ℓ + 1 : ℕ) : ℂ) := by push_cast; ring
  have hneg : 1 - (2 * (ℓ : ℂ) + 2) = -((2 * ℓ + 1 : ℕ) : ℂ) := by push_cast; ring
  have hint : ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (a - 1) * cexp (-t) *
        ((t : ℂ) + 2 * ρ * I) ^ (2 * (ℓ : ℂ) + 2 - a - 1) =
      ∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ)) * (t : ℂ) ^ ((ℓ : ℂ) - (η : ℂ) * I) *
        ((t : ℂ) + 2 * (ρ : ℂ) * I) ^ ((ℓ : ℂ) + (η : ℂ) * I) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [ha]
    ring_nf
  rw [coulombHMinus_eq_whittakerW ℓ η hρ, whittakerW_def, hκ, hμ, hpow, cpow_natCast,
    kummerU_eq_cpow_mul_integral hare hz, hneg, cpow_neg, cpow_natCast, hint, ha,
    Gamma_natCast_add_one_sub_mul_I_eq_norm_mul_exp_neg_coulombPhase_mul_I, coulombC_def]
  have hΓ : (‖Gamma ((ℓ : ℂ) + 1 + η * I)‖ : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.2
      (Gamma_ne_zero_of_re_pos (re_natCast_add_one_add_mul_I_pos ℓ η))
  have hρ0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hf : ((2 * ℓ + 1)! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [zpow_neg, zpow_natCast, sub_eq_add_neg _ ((coulombPhase ℓ η : ℂ) * I), exp_add,
    show -(2 * (ρ : ℂ) * I) / 2 = -(ρ * I) by ring]
  push_cast
  rw [show -((π : ℂ) * η) / 2 = -(π * η / 2) by ring, exp_neg ((π : ℂ) * η / 2)]
  field_simp
  ring

end TauCeti
