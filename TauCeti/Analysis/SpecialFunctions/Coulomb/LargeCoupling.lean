/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Coulomb.PhaseShift
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Sector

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
    coulombPhase 0 η = η * Real.log ‖(1 + η * I : ℂ)‖ + arg (1 + η * I) / 2 - η +
      (stirlingRemainder (1 + η * I)).im := by
  have h := im_logGamma_natCast_add_one_add_mul_I 0 η
  rw [Nat.cast_zero, zero_add, logGamma_eq_add_stirlingRemainder] at h
  rw [← h]
  simp [mul_im, log_re, log_im]
  ring

/-- For `η > 0` the error of the asymptotic form of `σ_0` is at most a constant times `1/η`. -/
private theorem exists_abs_coulombPhase_zero_sub_le :
    ∃ C : ℝ, ∀ η : ℝ, 0 < η →
      |coulombPhase 0 η - (η * (Real.log η - 1) + π / 4)| ≤ C / η := by
  refine ⟨7 / 6, fun η hη => ?_⟩
  let z : ℂ := 1 + η * I
  have hre : z.re = 1 := by simp [z]
  have him : z.im = η := by simp [z]
  have hr : 0 ≤ z.re := hre.symm ▸ zero_le_one
  have hi : 0 < z.im := him.symm ▸ hη
  have hlog : |η * (Real.log ‖z‖ - Real.log η)| ≤ 1 / (2 * η) := by
    have h := abs_log_norm_sub_log_abs_im_le hi.ne'
    rw [hre, him, abs_of_pos hη] at h
    rw [abs_mul, abs_of_pos hη]
    exact (mul_le_mul_of_nonneg_left h hη.le).trans_eq (by field_simp)
  have harg := pi_div_two_sub_arg_le_div hr hi
  rw [hre, him] at harg
  have harg' := arg_le_pi_div_two_iff.mpr (Or.inl hr)
  have hnorm : η ≤ ‖z‖ := by simpa [him, abs_of_pos hη] using abs_im_le_norm z
  have hrem : |(stirlingRemainder z).im| ≤ 1 / (6 * η) := by
    have hz : z ≠ 0 := fun h => hi.ne' (by rw [h, zero_im])
    exact (abs_im_le_norm _).trans
      ((norm_stirlingRemainder_lt_of_re_nonneg hr hz).le.trans (by gcongr))
  rw [coulombPhase_zero_eq_add_stirlingRemainder]
  rw [abs_le] at hlog hrem ⊢
  simp only [div_eq_mul_inv, mul_inv_rev] at hlog hrem harg ⊢
  constructor <;> linarith [inv_pos.mpr hη]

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
