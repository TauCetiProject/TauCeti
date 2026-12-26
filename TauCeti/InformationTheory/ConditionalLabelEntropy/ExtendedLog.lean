/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.ConditionalLabelEntropy
public import Mathlib.Analysis.Asymptotics.ExpGrowth
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

/-!
# The information of an event as an extended logarithm

The information `TauCeti.atomInformation p` of an event of probability `p` is the image in
`[0, ∞]` of `-log p`, for the extended logarithm `ENNReal.log : ℝ≥0∞ → EReal`.

The rates of growth of the information of a sequence of events are therefore the negatives of the
exponential growth rates of their probabilities (`TauCeti.liminf_atomInformation_div_eq`,
`TauCeti.limsup_atomInformation_div_eq`).
-/

public section

open ExpGrowth Filter
open scoped ENNReal

namespace TauCeti

/-- The information of `p` is `-log p`, for the extended logarithm, truncated to `[0, ∞]`. -/
theorem atomInformation_eq_toENNReal_neg_log (p : ℝ≥0∞) :
    atomInformation p = (-ENNReal.log p).toENNReal := by
  rcases eq_or_ne p 0 with rfl | h0
  · simp
  rcases eq_or_ne p ∞ with rfl | htop
  · simp [atomInformation_def]
  rw [atomInformation_of_ne_zero h0, ENNReal.log_pos_real h0 htop, ← EReal.coe_neg,
    EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]

/-- For a positive horizon `n`, the information of `p` per unit of time is `-(log p / n)`, truncated
to `[0, ∞]`. -/
theorem atomInformation_div_eq (p : ℝ≥0∞) {n : ℕ} (hn : 0 < n) :
    atomInformation p / n = (-(ENNReal.log p / n)).toENNReal := by
  have hinv : ((n : EReal)⁻¹).toENNReal = (n : ℝ≥0∞)⁻¹ := by
    rw [show ((n : EReal)⁻¹) = (((n : ℝ)⁻¹ : ℝ) : EReal) by simp [EReal.coe_inv],
      EReal.real_coe_toENNReal, ENNReal.ofReal_inv_of_pos (by exact_mod_cast hn),
      ENNReal.ofReal_natCast]
  rw [atomInformation_eq_toENNReal_neg_log, EReal.div_eq_inv_mul, ← mul_neg,
    EReal.toENNReal_mul (EReal.inv_nonneg_of_nonneg n.cast_nonneg'), hinv, div_eq_mul_inv,
    mul_comm]

/-- The lower rate of the information of a sequence `p n` is the negative of the exponential upper
growth rate of `p`, truncated to `[0, ∞]`. -/
theorem liminf_atomInformation_div_eq (p : ℕ → ℝ≥0∞) :
    liminf (fun n : ℕ ↦ atomInformation (p n) / n) atTop = (-expGrowthSup p).toENNReal := by
  rw [expGrowthSup_def, LinearGrowth.linearGrowthSup, ← EReal.liminf_neg,
    Monotone.map_liminf_of_continuousAt
    (fun _ _ ↦ EReal.toENNReal_le_toENNReal) _ EReal.continuous_toENNReal.continuousAt]
  exact liminf_congr ((eventually_gt_atTop 0).mono fun n hn ↦ atomInformation_div_eq (p n) hn)

/-- The upper rate of the information of a sequence `p n` is the negative of the exponential lower
growth rate of `p`, truncated to `[0, ∞]`. -/
theorem limsup_atomInformation_div_eq (p : ℕ → ℝ≥0∞) :
    limsup (fun n : ℕ ↦ atomInformation (p n) / n) atTop = (-expGrowthInf p).toENNReal := by
  rw [expGrowthInf_def, LinearGrowth.linearGrowthInf, ← EReal.limsup_neg,
    Monotone.map_limsup_of_continuousAt
    (fun _ _ ↦ EReal.toENNReal_le_toENNReal) _ EReal.continuous_toENNReal.continuousAt]
  exact limsup_congr ((eventually_gt_atTop 0).mono fun n hn ↦ atomInformation_div_eq (p n) hn)

end TauCeti
