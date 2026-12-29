/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Geometry.Euclidean.PlaneProjection.Energy
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import TauCeti.Analysis.SpecialFunctions.Beta.Trigonometric

/-!
# The constant in the averaging identity for energies

Averaging the `α`-energies of the projections of a plane measure over the directions `θ ∈ [0, π)`
multiplies its `α`-energy by `C_α = ∫⁻ θ in Ico 0 π, ENNReal.ofReal |cos θ| ^ (-α)`
(`TauCeti.setLIntegral_energy_map_planeLineProj`), which is finite exactly when `α < 1`
(`TauCeti.setLIntegral_abs_cos_rpow_lt_top_iff`). This file evaluates `C_α` for `α < 1` by the
trigonometric form of Euler's Beta integral, and determines how it blows up at the critical
exponent: `C_α` is asymptotic to `2 / (1 - α)` as `α` increases to `1`.

## Main results

* `TauCeti.setLIntegral_abs_cos_rpow_eq_ofReal_Gamma`:
  `C_α = √π Γ((1 - α) / 2) / Γ(1 - α / 2)` for `α < 1`.
* `TauCeti.tendsto_setLIntegral_abs_cos_rpow_mul_one_sub`: `C_α (1 - α) → 2` as `α` increases
  to `1`.

## References

* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, draft of 1 December 2015,
  proof of Theorem 3.5.1, where the constant appears.
* NIST Digital Library of Mathematical Functions, equation 5.12.2, <https://dlmf.nist.gov/5.12>.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Real Topology

namespace TauCeti

/-- For `α < 1` the constant of the averaging identity for energies is
`∫⁻ θ in Ico 0 π, |cos θ| ^ (-α) = √π Γ((1 - α) / 2) / Γ(1 - α / 2)`. For `α ≥ 1` it is `∞`, by
`TauCeti.setLIntegral_abs_cos_rpow_lt_top_iff`. -/
theorem setLIntegral_abs_cos_rpow_eq_ofReal_Gamma {α : ℝ} (hα : α < 1) :
    ∫⁻ θ in Ico 0 π, ENNReal.ofReal |Real.cos θ| ^ (-α) =
      ENNReal.ofReal (√π * Real.Gamma ((1 - α) / 2) / Real.Gamma (1 - α / 2)) := by
  have hπ : (0 : ℝ) ≤ π / 2 := by positivity
  have ha : 0 < (1 - α) / 2 := by linarith
  have hsin : ∀ u ∈ Ioo 0 (π / 2), 0 < Real.sin u := fun u hu =>
    Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])
  -- the Beta integral with exponents `2 * ((1 - α) / 2) - 1 = -α` and `2 * (1 / 2) - 1 = 0`
  have hexp : 2 * ((1 - α) / 2) - 1 = -α := by ring
  have hint := intervalIntegrable_sin_rpow_mul_cos_rpow ha one_half_pos
  have hval := integral_sin_rpow_mul_cos_rpow ha one_half_pos
  simp only [hexp, mul_one_div_cancel (two_ne_zero' ℝ), sub_self, Real.rpow_zero, mul_one]
    at hint hval
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hπ] at hint
  rw [intervalIntegral.integral_of_le hπ, integral_Ioc_eq_integral_Ioo] at hval
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioo 0 (π / 2))] fun u => Real.sin u ^ (-α) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun u hu => Real.rpow_nonneg (hsin u hu).le _
  rw [setLIntegral_abs_cos_rpow_eq, setLIntegral_congr_fun measurableSet_Ioo
    fun u hu => ENNReal.ofReal_rpow_of_pos (hsin u hu),
    ← ofReal_integral_eq_lintegral_ofReal hint hnonneg, hval, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul zero_le_two, mul_div_cancel₀ _ two_ne_zero, ProbabilityTheory.beta,
    Real.Gamma_one_half_eq, mul_comm √π, show (1 - α) / 2 + 1 / 2 = 1 - α / 2 by ring]

/-- The constant of the averaging identity for energies is asymptotic to `2 / (1 - α)` at the
critical exponent: `(1 - α) ∫⁻ θ in Ico 0 π, |cos θ| ^ (-α) → 2` as `α` increases to `1`. The limit
is one-sided because the constant is `∞` for `α ≥ 1`. -/
theorem tendsto_setLIntegral_abs_cos_rpow_mul_one_sub :
    Tendsto (fun α : ℝ => (∫⁻ θ in Ico 0 π, ENNReal.ofReal |Real.cos θ| ^ (-α)) *
      ENNReal.ofReal (1 - α)) (𝓝[<] 1) (𝓝 2) := by
  -- `(1 - α) Γ((1 - α) / 2) = 2 Γ((1 - α) / 2 + 1)` removes the singularity at `α = 1`
  have hcont : ContinuousAt (fun α : ℝ =>
      √π * (2 * Real.Gamma ((1 - α) / 2 + 1)) / Real.Gamma (1 - α / 2)) 1 := by
    have hΓ {f : ℝ → ℝ} (hf : ContinuousAt f 1) (h : 0 < f 1) :
        ContinuousAt (fun α => Real.Gamma (f α)) 1 :=
      (Real.hasDerivAt_Gamma_of_pos h).continuousAt.comp' hf
    exact ((hΓ (by fun_prop) (by norm_num)).const_mul 2 |>.const_mul √π).div
      (hΓ (by fun_prop) (by norm_num)) (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hval : √π * (2 * Real.Gamma ((1 - 1) / 2 + 1)) / Real.Gamma (1 - 1 / 2) = 2 := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.Gamma_one_half_eq]
    field_simp
    simp
  have hlim := (ENNReal.tendsto_ofReal (hval ▸ hcont.tendsto)).mono_left
    (nhdsWithin_le_nhds (s := Iio 1))
  rw [ENNReal.ofReal_ofNat] at hlim
  refine hlim.congr' (eventually_mem_nhdsWithin.mono fun α (hα : α < 1) => ?_)
  dsimp only
  rw [setLIntegral_abs_cos_rpow_eq_ofReal_Gamma hα, ← ENNReal.ofReal_mul' (by linarith),
    Real.Gamma_add_one (by linarith)]
  congr 1
  ring

end TauCeti
