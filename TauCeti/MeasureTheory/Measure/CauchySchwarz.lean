/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

import TauCeti.Analysis.MeanInequalities

/-!
# Quadratic bounds between measures

A bound `ρ s ^ 2 ≤ μ s * ν s` for all sets `s` is quadratic in the measures `ρ`, `μ` and `ν`. For
σ-finite `μ` and `ν` it follows from the family of linear inequalities `2 ρ ≤ q μ + q⁻¹ ν`, `q > 0`,
which is easier to check, since an inequality between combinations of measures can be tested on
fewer sets. It is the hypothesis of the Cauchy–Schwarz inequality for three measures,
`MeasureTheory.sq_lintegral_mul_le_of_forall_sq_apply_le`.

## Main results

* `MeasureTheory.Measure.sq_apply_le_mul_of_forall_two_smul_le`: for σ-finite `μ` and `ν`, if
  `2 ρ ≤ q μ + q⁻¹ ν` for all `q > 0`, then `ρ s ^ 2 ≤ μ s * ν s` for every set `s`.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory.Measure

variable {α : Type*} {mα : MeasurableSpace α} {ρ μ ν : Measure α}

/-- If `2 ρ ≤ q μ + q⁻¹ ν` for all `q > 0`, with `μ` and `ν` σ-finite, then
`ρ s ^ 2 ≤ μ s * ν s` for every set `s`. -/
theorem sq_apply_le_mul_of_forall_two_smul_le [SigmaFinite μ] [SigmaFinite ν]
    (h : ∀ q : ℝ≥0, q ≠ 0 → (2 : ℝ≥0) • ρ ≤ q • μ + q⁻¹ • ν) (s : Set α) :
    ρ s ^ 2 ≤ μ s * ν s := by
  let S := spanningSets (μ + ν)
  have hS (n : ℕ) : ρ (s ∩ S n) ^ 2 ≤ μ s * ν s := by
    have hfin : μ (s ∩ S n) + ν (s ∩ S n) < ∞ :=
      (measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top (μ + ν) n)
    have key (q : ℝ≥0) (hq : q ≠ 0) :
        2 * ρ (s ∩ S n) ≤ q * μ (s ∩ S n) + (q⁻¹ : ℝ≥0) * ν (s ∩ S n) := by
      simpa only [add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul,
        ENNReal.coe_ofNat] using h q hq (s ∩ S n)
    refine le_trans ?_ (mul_le_mul' (measure_mono (μ := μ) (inter_subset_left (t := S n)))
      (measure_mono (μ := ν) (inter_subset_left (t := S n))))
    have hρ : ρ (s ∩ S n) ≠ ∞ := by
      refine ne_top_of_le_ne_top hfin.ne ?_
      calc ρ (s ∩ S n) ≤ 2 * ρ (s ∩ S n) := le_mul_of_one_le_left' one_le_two
        _ ≤ _ := by simpa using key 1 one_ne_zero
    generalize ρ (s ∩ S n) = r at *
    generalize μ (s ∩ S n) = a at *
    generalize ν (s ∩ S n) = b at *
    lift r to ℝ≥0 using hρ
    lift a to ℝ≥0 using (ENNReal.add_lt_top.1 hfin).1.ne
    lift b to ℝ≥0 using (ENNReal.add_lt_top.1 hfin).2.ne
    exact_mod_cast NNReal.sq_le_mul_of_forall_two_mul_le fun q hq ↦ mod_cast key q hq
  have hmono : Monotone fun n ↦ s ∩ S n :=
    fun m n hmn ↦ inter_subset_inter_right s (monotone_spanningSets (μ + ν) hmn)
  have hlim := tendsto_measure_iUnion_atTop (μ := ρ) hmono
  rw [← inter_iUnion, iUnion_spanningSets, inter_univ] at hlim
  exact le_of_tendsto' (((ENNReal.continuous_pow 2).tendsto _).comp hlim) hS

end MeasureTheory.Measure
