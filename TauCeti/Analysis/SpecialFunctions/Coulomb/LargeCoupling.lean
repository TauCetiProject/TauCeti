/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Coulomb.PhaseShift
import Mathlib.Analysis.Complex.Arg
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Remainder

/-!
# The Coulomb phase shift and normalising constant for large coupling

For the Coulomb parameter `η → ±∞`, Stirling's formula on the line `Re z = 1` gives the asymptotic
forms of the phase shift `σ_0(η)` of `Γ(1 + iη)`, and the closed form of `C_0(η)²` gives those of
the normalising constant `C_0(η)`.

## Main results

* `TauCeti.isBigO_coulombPhase_zero_sub_atTop`, `TauCeti.isBigO_coulombPhase_zero_sub_atBot`:
  `σ_0(η) = η(ln η − 1) + π/4 + O(1/η)` as `η → ∞`, and
  `σ_0(η) = η(ln(−η) − 1) − π/4 + O(1/η)` as `η → −∞`.
* `TauCeti.tendsto_coulombPhase_zero_atTop`, `TauCeti.tendsto_coulombPhase_zero_atBot`: the same
  forms with remainder `o(1)` (DLMF 33.10.6 and 33.10.10).
* `TauCeti.isEquivalent_coulombC_zero_atTop`, `TauCeti.isEquivalent_coulombC_zero_atBot`:
  `C_0(η) ∼ (2πη)^{1/2} e^{−πη}` as `η → ∞` and `C_0(η) ∼ (−2πη)^{1/2}` as `η → −∞`
  (DLMF 33.10.6 and 33.10.10).

The phase is read off from the Stirling remainder of `logGamma` at `1 + iη`, and the case
`η → −∞` or `η → ∞` of each statement follows from the other one by reflection.

These limits are also in B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
`DLMF/Coulomb/RhoEtaLimits/PhaseAndNormalization.lean`, where the phase comes from Binet's
integral.

## References

* *NIST Digital Library of Mathematical Functions*, §33.10(ii)–(iii), <https://dlmf.nist.gov/33.10>.
-/

public section

open Asymptotics Complex Filter Topology
open scoped Real

namespace TauCeti

/-! ### The phase shift -/

/-- Stirling's formula for the phase of `Γ(1 + iη)`, with the remainder kept. -/
private theorem coulombPhase_zero_eq_add_stirlingRemainder (η : ℝ) :
    coulombPhase 0 η = η * Real.log √(1 + η ^ 2) + Real.arctan η / 2 - η +
      (stirlingRemainder (1 + η * I)).im := by
  have harg : arg (1 + η * I) = Real.arctan η := by
    rw [arg_of_re_nonneg (by simp), Real.arctan_eq_arcsin]
    simpa using congrArg (fun x => Real.arcsin (η / x)) (norm_add_mul_I 1 η)
  have hnorm : ‖(1 + η * I : ℂ)‖ = √(1 + η ^ 2) := by simpa using norm_add_mul_I 1 η
  have h := im_logGamma_natCast_add_one_add_mul_I 0 η
  rw [Nat.cast_zero, zero_add, logGamma_eq_add_stirlingRemainder] at h
  rw [← h]
  simp [mul_im, log_re, log_im, harg, hnorm]
  ring

/-- For `η > 0` the error of the asymptotic form of `σ_0` is at most a constant times `1/η`. -/
private theorem exists_abs_coulombPhase_zero_sub_le :
    ∃ C : ℝ, ∀ η : ℝ, 0 < η →
      |coulombPhase 0 η - (η * (Real.log η - 1) + π / 4)| ≤ C / η := by
  obtain ⟨C, hC, hR⟩ := exists_norm_iteratedDeriv_stirlingRemainder_le 0 (half_pos Real.pi_pos)
  refine ⟨1 + C, fun η hη => ?_⟩
  have hη' : η⁻¹ * η = 1 := inv_mul_cancel₀ hη.ne'
  have hη₀ : 0 < η⁻¹ := inv_pos.2 hη
  have hlog : Real.log √(1 + η ^ 2) = Real.log η + Real.log (1 + η⁻¹ ^ 2) / 2 := by
    rw [Real.log_sqrt (by positivity), show 1 + η ^ 2 = η ^ 2 * (1 + η⁻¹ ^ 2) by field_simp; ring,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have hlog₀ : 0 ≤ Real.log (1 + η⁻¹ ^ 2) := Real.log_nonneg (by linarith [sq_nonneg η⁻¹])
  have hlog₁ : Real.log (1 + η⁻¹ ^ 2) ≤ η⁻¹ ^ 2 :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)
  have hatan : Real.arctan η = π / 2 - Real.arctan η⁻¹ := by
    rw [Real.arctan_inv_of_pos hη]
    ring
  have hatan₀ : 0 ≤ Real.arctan η⁻¹ := Real.arctan_nonneg.2 hη₀.le
  have hatan₁ : Real.arctan η⁻¹ ≤ η⁻¹ := Real.arctan_le_self hη₀.le
  have him : |(stirlingRemainder (1 + η * I)).im| ≤ C * η⁻¹ := by
    have hz : (1 + η * I : ℂ) ≠ 0 := fun h => by simpa using congrArg re h
    have hsec : |(1 + η * I : ℂ).arg| ≤ π - π / 2 := by
      rw [show π - π / 2 = π / 2 by ring]
      exact abs_arg_le_pi_div_two_iff.2 (by simp)
    have hle : η ≤ ‖(1 + η * I : ℂ)‖ := by
      simpa [abs_of_pos hη] using abs_im_le_norm (1 + η * I : ℂ)
    have h := hR _ hsec hz
    rw [iteratedDeriv_zero, zero_add, pow_one] at h
    calc _ ≤ _ := (abs_im_le_norm _).trans h
      _ ≤ C / η := by gcongr
      _ = _ := div_eq_mul_inv _ _
  rw [coulombPhase_zero_eq_add_stirlingRemainder, hlog, hatan, div_eq_mul_inv (1 + C)]
  have h₁ : 0 ≤ η * Real.log (1 + η⁻¹ ^ 2) := by positivity
  have h₂ : η * Real.log (1 + η⁻¹ ^ 2) ≤ η⁻¹ :=
    (mul_le_mul_of_nonneg_left hlog₁ hη.le).trans_eq (by linear_combination η⁻¹ * hη')
  rw [abs_le] at him ⊢
  constructor <;> linarith

/-- **The phase shift for large repulsive coupling**, with the order of the remainder:
`σ_0(η) = η(ln η − 1) + π/4 + O(1/η)` as `η → ∞`. -/
theorem isBigO_coulombPhase_zero_sub_atTop :
    (fun η : ℝ => coulombPhase 0 η - (η * (Real.log η - 1) + π / 4)) =O[atTop]
      fun η => η⁻¹ := by
  obtain ⟨C, hC⟩ := exists_abs_coulombPhase_zero_sub_le
  refine IsBigO.of_bound C ((eventually_gt_atTop 0).mono fun η hη => ?_)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (inv_nonneg.2 hη.le), ← div_eq_mul_inv]
  exact hC η hη

/-- **The phase shift for large attractive coupling**, with the order of the remainder:
`σ_0(η) = η(ln(−η) − 1) − π/4 + O(1/η)` as `η → −∞`. -/
theorem isBigO_coulombPhase_zero_sub_atBot :
    (fun η : ℝ => coulombPhase 0 η - (η * (Real.log (-η) - 1) - π / 4)) =O[atBot]
      fun η => η⁻¹ := by
  refine ((isBigO_coulombPhase_zero_sub_atTop.comp_tendsto tendsto_neg_atBot_atTop).neg_left
    |>.congr (fun η => ?_) fun η => inv_neg).trans (isBigO_refl _ _).neg_left
  simp only [Function.comp_apply, coulombPhase_neg]
  ring

/-- **The phase shift for large repulsive coupling** (DLMF 33.10.6):
`σ_0(η) = η(ln η − 1) + π/4 + o(1)` as `η → ∞`. -/
theorem tendsto_coulombPhase_zero_atTop :
    Tendsto (fun η : ℝ => coulombPhase 0 η - (η * (Real.log η - 1) + π / 4)) atTop (𝓝 0) :=
  isBigO_coulombPhase_zero_sub_atTop.trans_tendsto tendsto_inv_atTop_zero

/-- **The phase shift for large attractive coupling** (DLMF 33.10.10):
`σ_0(η) = η(ln(−η) − 1) − π/4 + o(1)` as `η → −∞`. -/
theorem tendsto_coulombPhase_zero_atBot :
    Tendsto (fun η : ℝ => coulombPhase 0 η - (η * (Real.log (-η) - 1) - π / 4)) atBot (𝓝 0) :=
  isBigO_coulombPhase_zero_sub_atBot.trans_tendsto tendsto_inv_atBot_zero

/-! ### The normalising constant -/

/-- **The normalising constant for large attractive coupling** (DLMF 33.10.10):
`C_0(η) ∼ (−2πη)^{1/2}` as `η → −∞`. -/
theorem isEquivalent_coulombC_zero_atBot :
    coulombC 0 ~[atBot] fun η => √(-(2 * π * η)) := by
  have hexp : Tendsto (fun η : ℝ => √(1 - Real.exp (2 * π * η))⁻¹) atBot (𝓝 1) := by
    have h : Tendsto (fun η : ℝ => Real.exp (2 * π * η)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot Real.two_pi_pos)
    simpa using ((h.const_sub 1).inv₀ (by simp)).sqrt
  refine ((IsEquivalent.refl (u := fun η : ℝ => √(-(2 * π * η)))).mul_of_tendsto_one
    hexp).congr_left ?_
  filter_upwards [eventually_lt_atBot 0] with η hη
  have hη' : 0 < -(2 * π * η) := by nlinarith [Real.two_pi_pos]
  rw [Pi.mul_apply, ← Real.sqrt_mul hη'.le, ← Real.sqrt_sq (coulombC_pos 0 η).le,
    coulombC_sq 0 hη.ne]
  congr 1
  rw [← neg_sub (Real.exp _), inv_neg]
  simp [div_eq_mul_inv]

/-- **The normalising constant for large repulsive coupling** (DLMF 33.10.6):
`C_0(η) ∼ (2πη)^{1/2} e^{−πη}` as `η → ∞`. -/
theorem isEquivalent_coulombC_zero_atTop :
    coulombC 0 ~[atTop] fun η => √(2 * π * η) * Real.exp (-(π * η)) := by
  refine (((isEquivalent_coulombC_zero_atBot.comp_tendsto tendsto_neg_atTop_atBot).mul
    (IsEquivalent.refl (u := fun η => Real.exp (-(π * η))))).congr_left
      (.of_forall fun η => ?_)).congr_right (.of_forall fun η => ?_)
  · rw [Pi.mul_apply, Function.comp_apply, coulombC_neg, mul_right_comm, ← Real.exp_add]
    simp
  · simp

end TauCeti
