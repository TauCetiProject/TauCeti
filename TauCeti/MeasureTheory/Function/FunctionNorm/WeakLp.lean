/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.FunctionNorm.Marcinkiewicz
public import TauCeti.MeasureTheory.Function.Lp.WeakLp
import Mathlib.Tactic.Ring

/-!
# The power Marcinkiewicz norm on weak Lebesgue spaces

The power Marcinkiewicz space and the real interpolation realization of weak
`Lᵖ` have the same a.e. representatives and the same norm.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.WeakLp

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ}

/-- The power Marcinkiewicz function norm agrees with the extended weak Lebesgue norm. -/
theorem marcinkiewicz_eNormOf_eq (u : WeakLp ℝ p μ) :
    (FunctionNorm.marcinkiewicz μ (fun t => t ^ (1 - p⁻¹))).eNormOf (toAEEqFun u) = ‖u‖ₑ := by
  rw [eNorm_eq_iSup_lintegral, FunctionNorm.eNormOf_def, FunctionNorm.marcinkiewicz_apply]
  refine iSup_congr fun t => iSup_congr fun ht => ?_
  rw [μ.decreasingRearrangement_congr_ae (AEEqFun.coeFn_comp _ continuous_eNorm _),
    div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos ht _),
    ← Real.rpow_neg ht.le, neg_sub, mul_comm]
  rfl

/-- Finite power Marcinkiewicz norm implies the weak Lorentz membership condition. -/
theorem memLorentz_of_mem_marcinkiewicz (hp : 1 < p)
    (u : (FunctionNorm.marcinkiewicz μ (fun t => t ^ (1 - p⁻¹))).space) :
    MemLorentz (u.val : α → ℝ) (ENNReal.ofReal p) ∞ μ := by
  let ρ := FunctionNorm.marcinkiewicz μ (fun t => t ^ (1 - p⁻¹))
  let a := u.val.comp (‖·‖ₑ) continuous_eNorm
  have ha : ⇑a =ᵐ[μ] fun x => ‖u.val x‖ₑ := AEEqFun.coeFn_comp _ continuous_eNorm _
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [memLorentz_iff, eLorentzNorm_top_eq_iSup_Ioi u.val.aestronglyMeasurable
    (ENNReal.ofReal_ne_zero_iff.2 hp0), ← ENNReal.ofReal_inv_of_pos hp0,
    ENNReal.toReal_ofReal (inv_nonneg.2 hp0.le)]
  refine lt_of_le_of_lt (iSup₂_le fun t ht => ?_) (FunctionNorm.mem_space_iff.1 u.property)
  rw [← μ.decreasingRearrangement_congr_ae ha]
  have hψ : 0 < t ^ (1 - p⁻¹) := Real.rpow_pos_of_pos ht _
  have h := FunctionNorm.mul_decreasingRearrangement_le_marcinkiewicz_mul
    (ψ := fun s => s ^ (1 - p⁻¹)) (t := t) a hψ
  change _ ≤ ρ a * ENNReal.ofReal (t ^ (1 - p⁻¹)) at h
  have he : ENNReal.ofReal (t ^ p⁻¹) * ENNReal.ofReal (t ^ (1 - p⁻¹)) = ENNReal.ofReal t := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ← Real.rpow_add ht,
      show p⁻¹ + (1 - p⁻¹) = 1 by ring, Real.rpow_one]
  rw [FunctionNorm.eNormOf_def]
  rw [← he, mul_right_comm] at h
  have hc := ENNReal.mul_inv_cancel (ENNReal.ofReal_ne_zero_iff.2 hψ) ENNReal.ofReal_ne_top
  simpa only [mul_assoc, hc, mul_one] using
    mul_le_mul_left h (ENNReal.ofReal (t ^ (1 - p⁻¹)))⁻¹

/-- For `1 < p`, weak `Lᵖ` is linearly isometric to the power Marcinkiewicz space. -/
@[expose] def linearIsometryEquivMarcinkiewicz (hp : 1 < p) :
    WeakLp ℝ p μ ≃ₗᵢ[ℝ] (FunctionNorm.marcinkiewicz μ (fun t => t ^ (1 - p⁻¹))).space := by
  let ρ := FunctionNorm.marcinkiewicz μ (fun t => t ^ (1 - p⁻¹))
  let T : WeakLp ℝ p μ →ₗ[ℝ] ρ.space := toAEEqFun.codRestrict ρ.space fun u => by
    rw [FunctionNorm.mem_space_iff, marcinkiewicz_eNormOf_eq]
    exact eNorm_lt_top
  have hT (u : WeakLp ℝ p μ) : (T u).val = toAEEqFun u := rfl
  have hinj : Function.Injective T := fun u v h =>
    toAEEqFun_injective (congrArg Subtype.val h)
  have hsurj : Function.Surjective T := by
    intro v
    obtain ⟨u, hu⟩ := (exists_ae_eq_iff_memLorentz hp).2 (memLorentz_of_mem_marcinkiewicz hp v)
    exact ⟨u, Subtype.ext (AEEqFun.ext hu)⟩
  refine ⟨LinearEquiv.ofBijective T ⟨hinj, hsurj⟩, fun u => ?_⟩
  change ‖T u‖ = ‖u‖
  have he : ENNReal.ofReal ‖T u‖ = ENNReal.ofReal ‖u‖ := by
    rw [FunctionNorm.ofReal_norm_eq_eNormOf, hT, marcinkiewicz_eNormOf_eq, ofReal_norm]
  simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using congrArg ENNReal.toReal he

/-- The isometry retains the original a.e. representative. -/
theorem val_linearIsometryEquivMarcinkiewicz (hp : 1 < p) (u : WeakLp ℝ p μ) :
    (linearIsometryEquivMarcinkiewicz hp u).val = toAEEqFun u := rfl

end TauCeti.WeakLp
