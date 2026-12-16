/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.SpecialFunctions.Airy.Basic
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.Analysis.SpecialFunctions.Airy.CubicIntegral
import TauCeti.Analysis.SpecialFunctions.Gamma.Multiplication
import TauCeti.Analysis.SpecialFunctions.MacdonaldIntegral

/-!
# The Mellin transform of the Airy function

For `Re α > 0`,

`∫₀^∞ t^{α-1} Ai(t) dt = Γ(α) / (3^{(α+2)/3} Γ(α/3 + 2/3))`,

and the integral converges absolutely (DLMF 9.10.17).

For `t > 0`, `Ai(t)` is a multiple of the Macdonald integral `∫₀^∞ s^{-2/3} e^{-s-c/s} ds` at
`c = t³/9`, whose Mellin transform in `c` is a product of two Gamma functions. The substitution
`c = t³/9` gives `∫₀^∞ t^{α-1} Ai(t) dt` as a multiple of `Γ(α/3) Γ(α/3 + 1/3)`, and Gauss's
triplication formula for `Γ(α)` turns this into the quotient above.

## Main results

* `TauCeti.hasMellin_airyAi`: the Mellin transform of `Ai`, with its convergence.
* `TauCeti.airyAi_mellin`: its value as an integral, DLMF 9.10.17.

## References

* NIST *Digital Library of Mathematical Functions*, 9.10.17, <https://dlmf.nist.gov/9.10.E17>.

The route through the Macdonald integral and the triplication formula is adapted from B. Braams,
`lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
`DLMF/Airy/Integrals/HalfLineLaplace/MellinStieltjesAndTails.lean` (`airyAi_mellin`).
-/

public section

open Complex MeasureTheory Set
open scoped Real

namespace TauCeti

/-- Gauss's triplication formula, solved for the product of the first two factors. -/
private theorem Gamma_div_three_mul_Gamma_div_three_add {α : ℂ} (hα : 0 < α.re) :
    Gamma (α / 3) * Gamma (α / 3 + 1 / 3) =
      2 * π * (3 : ℂ) ^ (1 / 2 - α) * Gamma α / Gamma (α / 3 + 2 / 3) := by
  have hΓ : Gamma (α / 3 + 2 / 3) ≠ 0 :=
    Gamma_ne_zero_of_re_pos (by simp only [add_re, div_ofNat_re, re_ofNat]; positivity)
  have h := Gamma_mul_Gamma_add_third (α / 3)
  rw [mul_div_cancel₀ α three_ne_zero] at h
  rw [eq_div_iff hΓ, h]

/-- The powers of `3` that arise in the Mellin transform of `Ai`. -/
private theorem three_cpow_collect (α : ℂ) :
    (√3 : ℂ) * (3 : ℂ) ^ (-2 / 3 : ℂ) * (3 : ℂ)⁻¹ * ((9⁻¹ : ℝ) : ℂ) ^ (-(α / 3)) *
      (3 : ℂ) ^ (1 / 2 - α) = ((3 : ℂ) ^ ((α + 2) / 3))⁻¹ := by
  have h3 : (3 : ℂ) ≠ 0 := three_ne_zero
  have h2 : (√3 : ℂ) = (3 : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow (by norm_num)]
    norm_num
  have h9 : ((9⁻¹ : ℝ) : ℂ) ^ (-(α / 3)) = (3 : ℂ) ^ (2 * α / 3) := by
    have hlog : Real.log 9⁻¹ = -2 * Real.log 3 := by
      rw [Real.log_inv, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]
      push_cast
      ring
    rw [cpow_def_of_ne_zero (by norm_num), cpow_def_of_ne_zero h3, ← ofReal_log (by norm_num),
      hlog, ← ofReal_ofNat 3, ← ofReal_log (by norm_num)]
    congr 1
    push_cast
    ring
  rw [h2, h9, ← cpow_neg_one, ← cpow_neg, ← cpow_add _ _ h3, ← cpow_add _ _ h3, ← cpow_add _ _ h3,
    ← cpow_add _ _ h3]
  congr 1
  ring

/-- **The Mellin transform of `Ai`** (DLMF 9.10.17), with its absolute convergence: for
`Re α > 0` it is `Γ(α) / (3^{(α+2)/3} Γ(α/3 + 2/3))`. -/
theorem hasMellin_airyAi {α : ℂ} (hα : 0 < α.re) :
    HasMellin (fun t : ℝ ↦ airyAi t) α
      (Gamma α / ((3 : ℂ) ^ ((α + 2) / 3) * Gamma (α / 3 + 2 / 3))) := by
  set M : ℝ → ℂ := fun c ↦
    ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (((1 / 3 : ℝ) : ℂ) - 1) * Real.exp (-(s + c / s)) with hMdef
  have hα3 : 0 < (α / 3).re := by simpa using hα
  have hM : HasMellin M (α / 3) (Gamma (α / 3) * Gamma (α / 3 + 1 / 3)) := by
    have h := hasMellin_integral_cpow_mul_exp_neg_add_div_Ioi (a := ((1 / 3 : ℝ) : ℂ)) hα3
      (by rw [add_re, ofReal_re]; positivity)
    rwa [show α / 3 + ((1 / 3 : ℝ) : ℂ) = α / 3 + 1 / 3 by push_cast; rfl] at h
  have hα3' : α / ((3 : ℝ) : ℂ) = α / 3 := by rw [ofReal_ofNat]
  have hc : MellinConvergent (fun t : ℝ ↦ M (9⁻¹ * t ^ (3 : ℝ))) α := by
    refine (MellinConvergent.comp_rpow (f := fun x ↦ M (9⁻¹ * x)) (by norm_num)).mpr ?_
    rw [hα3']
    exact (MellinConvergent.comp_mul_left (by norm_num)).mpr hM.1
  have hv : mellin (fun t : ℝ ↦ M (9⁻¹ * t ^ (3 : ℝ))) α =
      (3 : ℂ)⁻¹ * (((9⁻¹ : ℝ) : ℂ) ^ (-(α / 3)) * (Gamma (α / 3) * Gamma (α / 3 + 1 / 3))) := by
    rw [mellin_comp_rpow (fun x ↦ M (9⁻¹ * x)), hα3', mellin_comp_mul_left M _ (by norm_num), hM.2,
      abs_of_pos (by norm_num), real_smul, smul_eq_mul, ofReal_inv, ofReal_ofNat]
  have h := hasMellin_const_smul hc (√3 / (2 * π) * (3 : ℂ) ^ (-2 / 3 : ℂ))
  have hval : (√3 / (2 * π) * (3 : ℂ) ^ (-2 / 3 : ℂ)) •
      mellin (fun t : ℝ ↦ M (9⁻¹ * t ^ (3 : ℝ))) α =
        Gamma α / ((3 : ℂ) ^ ((α + 2) / 3) * Gamma (α / 3 + 2 / 3)) := by
    have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [hv, Gamma_div_three_mul_Gamma_div_three_add hα, smul_eq_mul, div_eq_mul_inv (Gamma α),
      mul_inv, ← three_cpow_collect]
    field_simp
  rw [hval] at h
  refine (hasMellin_congr fun t (ht : 0 < t) ↦ ?_).mp h
  rw [smul_eq_mul, airyAi_ofReal_eq_integral_cpow_mul_exp_neg_add_div_Ioi ht, hMdef,
    Real.rpow_ofNat, inv_mul_eq_div]

/-- **The Mellin transform of `Ai`** (DLMF 9.10.17): for `Re α > 0`,
`∫₀^∞ t^{α-1} Ai(t) dt = Γ(α) / (3^{(α+2)/3} Γ(α/3 + 2/3))`. -/
theorem airyAi_mellin {α : ℂ} (hα : 0 < α.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (α - 1) * airyAi t =
      Gamma α / ((3 : ℂ) ^ ((α + 2) / 3) * Gamma (α / 3 + 2 / 3)) := by
  simpa only [mellin, smul_eq_mul] using (hasMellin_airyAi hα).2

end TauCeti
