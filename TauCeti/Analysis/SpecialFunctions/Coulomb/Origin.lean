/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Coulomb.Wave
import Mathlib.Analysis.Calculus.Deriv.Star
import TauCeti.Basic.Complex.Basic

/-!
# The irregular Coulomb waves at the origin

The outgoing and incoming waves `H^±_ℓ(η, ρ)` and the irregular wave `G_ℓ(η, ρ)` grow like
`ρ^{−ℓ}` as `ρ → 0⁺` (for `ℓ = 0` they tend to a nonzero limit), with the same leading term
(DLMF 33.5.2):

`ρ^ℓ G_ℓ(η, ρ) → 1/((2ℓ + 1) C_ℓ(η))` as `ρ → 0⁺`, and likewise for `H^±_ℓ`.

Their derivatives behave like the derivative of this leading term (DLMF 33.5.2):
`ρ^{ℓ+1} G′_ℓ(η, ρ) → −ℓ/((2ℓ + 1) C_ℓ(η))`, and likewise for `H^±_ℓ`. These are the irregular
counterparts of `F_ℓ ∼ C_ℓ(η) ρ^{ℓ+1}` (`TauCeti.isEquivalent_coulombF_nhds_zero`).

Write `H⁺_ℓ(η, ρ) = (−i)^ℓ e^{πη/2 + iσ_ℓ(η)} W_{−iη, ℓ+½}(−2iρ)` (DLMF 33.2.7). Whittaker's
function has the leading term `z^ℓ W_{κ,ℓ+½}(z) → Γ(2ℓ + 1)/Γ(ℓ + 1 − κ)` at the origin
(DLMF §13.14(iii)). At `z = −2iρ` the powers of `−i` cancel up to `2^{−ℓ}`, and
`Γ(ℓ + 1 + iη) = |Γ(ℓ + 1 + iη)| e^{iσ_ℓ(η)}` (DLMF 33.2.10) cancels the phase. The limit is the
real number `2^{−ℓ} e^{πη/2} (2ℓ)!/|Γ(ℓ + 1 + iη)| = 1/((2ℓ + 1) C_ℓ(η))`. Since
`H⁻_ℓ = conj H⁺_ℓ` and `G_ℓ = (H⁺_ℓ + H⁻_ℓ)/2`, the incoming and the irregular waves have the same
limit. The derivatives follow in the same way from the leading term
`z^{ℓ+1} W'_{κ,ℓ+½}(z) → −ℓ Γ(2ℓ + 1)/Γ(ℓ + 1 − κ)` of the derivative of `W`.

## Main results

* `TauCeti.tendsto_pow_mul_coulombHPlus`, `TauCeti.tendsto_pow_mul_coulombHMinus`: the leading
  term of `H^±_ℓ` at the origin.
* `TauCeti.tendsto_pow_mul_coulombG`: the leading term of `G_ℓ` at the origin (DLMF 33.5.2).
* `TauCeti.tendsto_pow_mul_deriv_coulombHPlus`, `TauCeti.tendsto_pow_mul_deriv_coulombHMinus`,
  `TauCeti.tendsto_pow_mul_deriv_coulombG`: the leading terms of the derivatives.

## References

* NIST Digital Library of Mathematical Functions, [33.5.2](https://dlmf.nist.gov/33.5.E2),
  [33.2.7](https://dlmf.nist.gov/33.2.E7) and [§13.14(iii)](https://dlmf.nist.gov/13.14.iii).
-/

public section

noncomputable section

open Complex Filter Set
open scoped Nat Real Topology ComplexConjugate

namespace TauCeti

/-- As `ρ → 0⁺`, the argument `−2iρ` of the Whittaker form tends to `0` within the slit plane. -/
private theorem tendsto_neg_two_mul_ofReal_mul_I :
    Tendsto (fun ρ : ℝ => -2 * (ρ : ℂ) * I) (𝓝[>] 0) (𝓝[slitPlane] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h : Continuous fun ρ : ℝ => -2 * (ρ : ℂ) * I := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ρ hρ
    simp [mem_slitPlane_iff, ne_of_gt hρ]

/-- The leading coefficient of `H⁺_ℓ` at the origin is `1/((2ℓ + 1) C_ℓ(η))`: the phase of
`Γ(ℓ + 1 + iη)` cancels `e^{iσ_ℓ(η)}`. -/
private theorem leading_coeff_eq (ℓ : ℕ) (η : ℝ) :
    ((2 : ℂ) ^ ℓ)⁻¹ * cexp ((π * η / 2 : ℝ) + (coulombPhase ℓ η : ℂ) * I) *
        (Gamma (2 * ((ℓ : ℂ) + 1 / 2)) * (Gamma (1 / 2 + ((ℓ : ℂ) + 1 / 2) - -(η * I)))⁻¹) =
      (((2 * ℓ + 1 : ℝ) * coulombC ℓ η)⁻¹ : ℝ) := by
  have h₁ : 2 * ((ℓ : ℂ) + 1 / 2) = ((2 * ℓ : ℕ) : ℂ) + 1 := by push_cast; ring
  have h₂ : 1 / 2 + ((ℓ : ℂ) + 1 / 2) - -(η * I) = (ℓ : ℂ) + 1 + η * I := by ring
  have hg := Gamma_natCast_add_one_add_mul_I_eq_norm_mul_exp_coulombPhase_mul_I ℓ η
  have hn : ‖Gamma ((ℓ : ℂ) + 1 + η * I)‖ ≠ 0 :=
    norm_ne_zero_iff.2 (Gamma_ne_zero_of_re_pos (re_natCast_add_one_add_mul_I_pos ℓ η))
  rw [h₁, h₂, Gamma_nat_eq_factorial, coulombC_def]
  conv_lhs => rw [hg]
  generalize ‖Gamma ((ℓ : ℂ) + 1 + η * I)‖ = g at hn ⊢
  have hfac : ((2 * ℓ + 1)! : ℝ) = (2 * ℓ + 1) * (2 * ℓ)! := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have he : cexp ((π * η / 2 : ℝ) + (coulombPhase ℓ η : ℂ) * I) =
      ((Real.exp (-(π * η) / 2))⁻¹ : ℝ) * cexp ((coulombPhase ℓ η : ℂ) * I) := by
    rw [exp_add, ← Real.exp_neg, ofReal_exp]
    ring_nf
  rw [he, hfac]
  have hE : cexp ((coulombPhase ℓ η : ℂ) * I) ≠ 0 := exp_ne_zero _
  have hl : (2 * ℓ + 1 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (2 * ℓ))
  push_cast
  field_simp

/-- **The leading term of `H⁺_ℓ` at the origin**:
`ρ^ℓ H⁺_ℓ(η, ρ) → 1/((2ℓ + 1) C_ℓ(η))` as `ρ → 0⁺`. -/
theorem tendsto_pow_mul_coulombHPlus (ℓ : ℕ) (η : ℝ) :
    Tendsto (fun ρ : ℝ => (ρ : ℂ) ^ ℓ * coulombHPlus ℓ η ρ) (𝓝[>] 0)
      (𝓝 ((((2 * ℓ + 1 : ℝ) * coulombC ℓ η)⁻¹ : ℝ) : ℂ)) := by
  have h := ((tendsto_cpow_mul_whittakerW_nhdsWithin_zero (-(η * I)) (μ := (ℓ : ℂ) + 1 / 2)
    (by norm_num; positivity)).comp (tendsto_neg_two_mul_ofReal_mul_I.mono_right
      (nhdsWithin_mono _ fun z hz => slitPlane_ne_zero hz))).const_mul
      (((2 : ℂ) ^ ℓ)⁻¹ * cexp ((π * η / 2 : ℝ) + (coulombPhase ℓ η : ℂ) * I))
  rw [leading_coeff_eq] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  rw [Function.comp_apply, coulombHPlus_eq_whittakerW ℓ η hρ,
    show (ℓ : ℂ) + 1 / 2 - 1 / 2 = (ℓ : ℕ) by ring, cpow_natCast,
    show -2 * (ρ : ℂ) * I = 2 * ((ρ : ℂ) * -I) by ring, mul_pow, mul_pow]
  have h2 : (2 : ℂ) ^ ℓ ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp

/-- **The leading term of `H⁻_ℓ` at the origin**:
`ρ^ℓ H⁻_ℓ(η, ρ) → 1/((2ℓ + 1) C_ℓ(η))` as `ρ → 0⁺`. -/
theorem tendsto_pow_mul_coulombHMinus (ℓ : ℕ) (η : ℝ) :
    Tendsto (fun ρ : ℝ => (ρ : ℂ) ^ ℓ * coulombHMinus ℓ η ρ) (𝓝[>] 0)
      (𝓝 ((((2 * ℓ + 1 : ℝ) * coulombC ℓ η)⁻¹ : ℝ) : ℂ)) := by
  have h := (continuous_conj.tendsto _).comp (tendsto_pow_mul_coulombHPlus ℓ η)
  rw [conj_ofReal] at h
  refine h.congr fun ρ => ?_
  simp

/-- **The leading term of `G_ℓ` at the origin** (DLMF 33.5.2):
`ρ^ℓ G_ℓ(η, ρ) → 1/((2ℓ + 1) C_ℓ(η))` as `ρ → 0⁺`, that is
`G_ℓ(η, ρ) ∼ ρ^{−ℓ}/((2ℓ + 1) C_ℓ(η))`. -/
theorem tendsto_pow_mul_coulombG (ℓ : ℕ) (η : ℝ) :
    Tendsto (fun ρ : ℝ => (ρ : ℂ) ^ ℓ * coulombG ℓ η ρ) (𝓝[>] 0)
      (𝓝 ((((2 * ℓ + 1 : ℝ) * coulombC ℓ η)⁻¹ : ℝ) : ℂ)) := by
  have h := ((tendsto_pow_mul_coulombHPlus ℓ η).add (tendsto_pow_mul_coulombHMinus ℓ η)).div_const
    (2 : ℂ)
  rw [add_self_div_two] at h
  refine h.congr fun ρ => ?_
  rw [coulombG_def]
  ring

/-! ### The derivatives -/

/-- The derivative of `H⁺_ℓ` at `ρ > 0` through its Whittaker form: the constant
`(−i)^ℓ e^{πη/2 + iσ_ℓ(η)}` times `−2i W'_{−iη,ℓ+½}(−2iρ)`. -/
private theorem hasDerivAt_coulombHPlus (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (coulombHPlus ℓ η)
      ((-I) ^ ℓ * cexp ((π * η / 2 : ℝ) + (coulombPhase ℓ η : ℂ) * I) *
        (deriv (whittakerW (-(η * I)) ((ℓ : ℂ) + 1 / 2)) (-2 * ρ * I) * (-2 * I))) ρ := by
  have hz : -2 * (ρ : ℂ) * I ∈ slitPlane := by simp [mem_slitPlane_iff, hρ.ne']
  have hlin : HasDerivAt (fun z : ℂ => -2 * z * I) (-2 * I) (ρ : ℂ) := by
    simpa using ((hasDerivAt_id (ρ : ℂ)).const_mul (-2)).mul_const I
  have hW := (((analyticOnNhd_whittakerW (-(η * I)) ((ℓ : ℂ) + 1 / 2) _
    hz).differentiableAt.hasDerivAt.comp (ρ : ℂ) hlin).const_mul
      ((-I) ^ ℓ * cexp ((π * η / 2 : ℝ) + (coulombPhase ℓ η : ℂ) * I))).comp_ofReal
  refine hW.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hρ] with x hx
  exact coulombHPlus_eq_whittakerW ℓ η hx

/-- `H⁻_ℓ = conj H⁺_ℓ` on the real line, so its derivative is the conjugate one. -/
private theorem hasDerivAt_coulombHMinus (ℓ : ℕ) (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (coulombHMinus ℓ η) (conj (deriv (coulombHPlus ℓ η) ρ)) ρ := by
  have h := (hasDerivAt_coulombHPlus ℓ η hρ).star
  rw [← (hasDerivAt_coulombHPlus ℓ η hρ).deriv] at h
  simp only [Complex.star_def, conj_coulombHPlus] at h
  exact h

/-- **The derivative of `H⁺_ℓ` at the origin**:
`ρ^{ℓ+1} H⁺′_ℓ(η, ρ) → −ℓ/((2ℓ + 1) C_ℓ(η))` as `ρ → 0⁺`. -/
theorem tendsto_pow_mul_deriv_coulombHPlus (ℓ : ℕ) (η : ℝ) :
    Tendsto (fun ρ : ℝ => (ρ : ℂ) ^ (ℓ + 1) * deriv (coulombHPlus ℓ η) ρ) (𝓝[>] 0)
      (𝓝 ((-ℓ * ((2 * ℓ + 1 : ℝ) * coulombC ℓ η)⁻¹ : ℝ) : ℂ)) := by
  have h := ((tendsto_cpow_mul_deriv_whittakerW_nhdsWithin_zero (-(η * I)) (μ := (ℓ : ℂ) + 1 / 2)
    (by norm_num; positivity)).comp
    tendsto_neg_two_mul_ofReal_mul_I).const_mul
      (((2 : ℂ) ^ ℓ)⁻¹ * cexp ((π * η / 2 : ℝ) + (coulombPhase ℓ η : ℂ) * I))
  have hv : ((2 : ℂ) ^ ℓ)⁻¹ * cexp ((π * η / 2 : ℝ) + (coulombPhase ℓ η : ℂ) * I) *
        ((1 / 2 - ((ℓ : ℂ) + 1 / 2)) * Gamma (2 * ((ℓ : ℂ) + 1 / 2)) *
          (Gamma (1 / 2 + ((ℓ : ℂ) + 1 / 2) - -(η * I)))⁻¹) =
      ((-ℓ * ((2 * ℓ + 1 : ℝ) * coulombC ℓ η)⁻¹ : ℝ) : ℂ) := by
    rw [ofReal_mul, ← leading_coeff_eq]
    push_cast
    ring
  rw [hv] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  rw [Function.comp_apply, (hasDerivAt_coulombHPlus ℓ η hρ).deriv,
    show (ℓ : ℂ) + 1 / 2 + 1 / 2 = ((ℓ + 1 : ℕ) : ℂ) by push_cast; ring, cpow_natCast,
    show -2 * (ρ : ℂ) * I = 2 * ((ρ : ℂ) * -I) by ring, mul_pow, mul_pow]
  have h2 : (2 : ℂ) ^ ℓ ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp
  ring

/-- **The derivative of `H⁻_ℓ` at the origin**:
`ρ^{ℓ+1} H⁻′_ℓ(η, ρ) → −ℓ/((2ℓ + 1) C_ℓ(η))` as `ρ → 0⁺`. -/
theorem tendsto_pow_mul_deriv_coulombHMinus (ℓ : ℕ) (η : ℝ) :
    Tendsto (fun ρ : ℝ => (ρ : ℂ) ^ (ℓ + 1) * deriv (coulombHMinus ℓ η) ρ) (𝓝[>] 0)
      (𝓝 ((-ℓ * ((2 * ℓ + 1 : ℝ) * coulombC ℓ η)⁻¹ : ℝ) : ℂ)) := by
  have h := (continuous_conj.tendsto _).comp (tendsto_pow_mul_deriv_coulombHPlus ℓ η)
  rw [conj_ofReal] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  simp [(hasDerivAt_coulombHMinus ℓ η hρ).deriv]

/-- **The derivative of `G_ℓ` at the origin** (DLMF 33.5.2):
`ρ^{ℓ+1} G′_ℓ(η, ρ) → −ℓ/((2ℓ + 1) C_ℓ(η))` as `ρ → 0⁺`, that is
`G′_ℓ(η, ρ) ∼ −ℓ ρ^{−ℓ−1}/((2ℓ + 1) C_ℓ(η))` for `ℓ ≥ 1`. -/
theorem tendsto_pow_mul_deriv_coulombG (ℓ : ℕ) (η : ℝ) :
    Tendsto (fun ρ : ℝ => (ρ : ℂ) ^ (ℓ + 1) * deriv (coulombG ℓ η) ρ) (𝓝[>] 0)
      (𝓝 ((-ℓ * ((2 * ℓ + 1 : ℝ) * coulombC ℓ η)⁻¹ : ℝ) : ℂ)) := by
  have h := ((tendsto_pow_mul_deriv_coulombHPlus ℓ η).add
    (tendsto_pow_mul_deriv_coulombHMinus ℓ η)).div_const (2 : ℂ)
  rw [add_self_div_two] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  have hG : HasDerivAt (coulombG ℓ η)
      ((deriv (coulombHPlus ℓ η) ρ + deriv (coulombHMinus ℓ η) ρ) / 2) ρ := by
    rw [funext (coulombG_def ℓ η)]
    exact (((hasDerivAt_coulombHPlus ℓ η hρ).differentiableAt.hasDerivAt).add
      (hasDerivAt_coulombHMinus ℓ η hρ).differentiableAt.hasDerivAt).div_const 2
  rw [hG.deriv]
  ring

end TauCeti
