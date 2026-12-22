/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.ConditionalLabelEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

/-!
# The information of an event as an extended logarithm

The information `TauCeti.atomInformation p` of an event of probability `p` is the image in
`[0, ∞]` of `-log p`, for the extended logarithm `ENNReal.log : ℝ≥0∞ → EReal`. In particular it is
antitone: smaller sets carry more information.
-/

public section

open Filter Topology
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

/-- Information decreases as the probability increases. -/
theorem antitone_atomInformation : Antitone atomInformation := fun p q hpq ↦ by
  rw [atomInformation_eq_toENNReal_neg_log, atomInformation_eq_toENNReal_neg_log]
  exact EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 (ENNReal.log_monotone hpq))

/-- An event of probability at most `exp (-t)` has information at least `t`. -/
theorem ofReal_le_atomInformation {p : ℝ≥0∞} {t : ℝ} (h : p ≤ ENNReal.ofReal (Real.exp (-t))) :
    ENNReal.ofReal t ≤ atomInformation p := by
  refine le_of_eq_of_le ?_ (antitone_atomInformation h)
  rw [atomInformation_ofReal_of_pos (Real.exp_pos _), Real.log_exp, neg_neg]

/-- The information of an event of positive probability, divided by `n`, tends to `0`. -/
theorem tendsto_atomInformation_div_atTop_zero {p : ℝ≥0∞} (hp : p ≠ 0) :
    Tendsto (fun n : ℕ ↦ atomInformation p / n) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero
    (Or.inr (atomInformation_eq_top_iff.not.2 hp))

end TauCeti
