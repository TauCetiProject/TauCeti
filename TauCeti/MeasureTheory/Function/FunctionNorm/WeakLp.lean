/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.FunctionNorm.Marcinkiewicz.Basic
public import TauCeti.MeasureTheory.Function.Lp.WeakLp.Basic
import Mathlib.Tactic.Ring

/-!
# The power Marcinkiewicz norm on weak Lebesgue spaces

For every `p`, the power Marcinkiewicz norm of a real weak `Lᵖ` class equals its weak
Lebesgue norm. When `1 < p`, the spaces also have the same a.e. representatives,
so this identification gives a linear isometric equivalence.

## References

* P. van den Bosch, *The Grothendieck property of Weak Lp spaces and Marcinkiewicz spaces*,
  master's thesis, TU Delft, 2019, Definition 3.6 and Lemmas 3.14 and 3.20.
* B. de Pagter and F. Sukochev, <https://arxiv.org/abs/1912.01162>, §5 and Corollary 6.4.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.WeakLp

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ}

/-- The power Marcinkiewicz function norm agrees with the extended weak Lebesgue norm. -/
theorem marcinkiewicz_eNormOf_eq (u : WeakLp ℝ p μ) :
    (FunctionNorm.marcinkiewicz μ (fun t => t ^ (1 - p⁻¹))).eNormOf (toAEEqFun u) = ‖u‖ₑ := by
  rw [eNorm_eq_iSup_integratedDecreasingRearrangement, FunctionNorm.eNormOf_def,
    FunctionNorm.marcinkiewicz_apply]
  refine iSup_congr fun t => iSup_congr fun ht => ?_
  rw [μ.integratedDecreasingRearrangement_congr_ae (AEEqFun.coeFn_comp _ continuous_eNorm _),
    div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos ht _),
    ← Real.rpow_neg ht.le, neg_sub, mul_comm]
  simp only [Function.comp_def]

/-- Finite power Marcinkiewicz norm implies the weak Lorentz membership condition. -/
theorem memLorentz_of_mem_marcinkiewicz (hp : 0 < p)
    (u : (FunctionNorm.marcinkiewicz μ (fun t => t ^ (1 - p⁻¹))).space) :
    MemLorentz (u.val : α → ℝ) (ENNReal.ofReal p) ∞ μ := by
  let a := u.val.comp (‖·‖ₑ) continuous_eNorm
  have ha : ⇑a =ᵐ[μ] fun x => ‖u.val x‖ₑ := AEEqFun.coeFn_comp _ continuous_eNorm _
  rw [memLorentz_iff, eLorentzNorm_top_eq_iSup_Ioi u.val.aestronglyMeasurable
    (ENNReal.ofReal_ne_zero_iff.2 hp), ← ENNReal.ofReal_inv_of_pos hp,
    ENNReal.toReal_ofReal (inv_nonneg.2 hp.le)]
  refine lt_of_le_of_lt (iSup₂_le fun t ht => ?_) (FunctionNorm.mem_space_iff.1 u.property)
  rw [← μ.decreasingRearrangement_congr_ae ha]
  have hψ : 0 < t ^ (1 - p⁻¹) := Real.rpow_pos_of_pos ht _
  have h := FunctionNorm.mul_decreasingRearrangement_le_marcinkiewicz_mul
    (ψ := fun s => s ^ (1 - p⁻¹)) (t := t) a hψ
  beta_reduce at h
  have he : ENNReal.ofReal (t ^ p⁻¹) * ENNReal.ofReal (t ^ (1 - p⁻¹)) = ENNReal.ofReal t := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ← Real.rpow_add ht,
      show p⁻¹ + (1 - p⁻¹) = 1 by ring, Real.rpow_one]
  rw [FunctionNorm.eNormOf_def]
  rw [← he, mul_right_comm] at h
  have hc := ENNReal.mul_inv_cancel (ENNReal.ofReal_ne_zero_iff.2 hψ) ENNReal.ofReal_ne_top
  simpa only [mul_assoc, hc, mul_one] using
    mul_le_mul_left h (ENNReal.ofReal (t ^ (1 - p⁻¹)))⁻¹

private def toMarcinkiewicz :
    WeakLp ℝ p μ →ₗ[ℝ] (FunctionNorm.marcinkiewicz μ (fun t => t ^ (1 - p⁻¹))).space :=
  toAEEqFun.codRestrict _ fun u => by
    rw [FunctionNorm.mem_space_iff, marcinkiewicz_eNormOf_eq]
    exact eNorm_lt_top

private theorem val_toMarcinkiewicz (u : WeakLp ℝ p μ) :
    (toMarcinkiewicz u).val = toAEEqFun u := by
  rw [toMarcinkiewicz, LinearMap.codRestrict_apply]

private theorem bijective_toMarcinkiewicz (hp : 1 < p) :
    Function.Bijective (toMarcinkiewicz (μ := μ) (p := p)) := by
  refine ⟨fun u v h => toAEEqFun_injective (congrArg Subtype.val h), ?_⟩
  intro v
  obtain ⟨u, hu⟩ := (exists_ae_eq_iff_memLorentz hp).2
    (memLorentz_of_mem_marcinkiewicz (zero_lt_one.trans hp) v)
  exact ⟨u, Subtype.ext (AEEqFun.ext hu)⟩

/-- For `1 < p`, weak `Lᵖ` is linearly isometric to the power Marcinkiewicz space. -/
def linearIsometryEquivMarcinkiewicz (hp : 1 < p) :
    WeakLp ℝ p μ ≃ₗᵢ[ℝ] (FunctionNorm.marcinkiewicz μ (fun t => t ^ (1 - p⁻¹))).space where
  toLinearEquiv := LinearEquiv.ofBijective toMarcinkiewicz (bijective_toMarcinkiewicz hp)
  norm_map' u := by
    rw [LinearEquiv.ofBijective_apply]
    have he : ENNReal.ofReal ‖toMarcinkiewicz u‖ = ENNReal.ofReal ‖u‖ := by
      rw [FunctionNorm.ofReal_norm_eq_eNormOf, val_toMarcinkiewicz,
        marcinkiewicz_eNormOf_eq, ofReal_norm]
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using congrArg ENNReal.toReal he

/-- The isometry retains the original a.e. representative. -/
@[simp] theorem val_linearIsometryEquivMarcinkiewicz (hp : 1 < p) (u : WeakLp ℝ p μ) :
    (linearIsometryEquivMarcinkiewicz hp u).val = toAEEqFun u := by
  rw [← LinearIsometryEquiv.coe_toLinearEquiv]
  unfold linearIsometryEquivMarcinkiewicz
  rw [LinearEquiv.ofBijective_apply, val_toMarcinkiewicz]

/-- The inverse isometry retains the original a.e. representative. -/
@[simp] theorem toAEEqFun_linearIsometryEquivMarcinkiewicz_symm (hp : 1 < p)
    (v : (FunctionNorm.marcinkiewicz μ (fun t => t ^ (1 - p⁻¹))).space) :
    toAEEqFun ((linearIsometryEquivMarcinkiewicz hp).symm v) = v.val := by
  rw [← val_linearIsometryEquivMarcinkiewicz hp, LinearIsometryEquiv.apply_symm_apply]

end TauCeti.WeakLp
