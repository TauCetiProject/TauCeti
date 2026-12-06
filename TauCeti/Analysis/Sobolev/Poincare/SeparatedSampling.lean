/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import TauCeti.Analysis.Sobolev.Poincare.TransverseBoundary

/-!
# Squared norm sampling on separated intervals

The squared values of a curve at separated points are controlled by its value and derivative
energies on an interval containing the points and a short right neighborhood of each. This is
the Sobolev step in passing from integral to discrete mean-square estimates.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Finset

/-- The right intervals of width `δ` at separated points in `[a, b]` have total
nonnegative integral at most that of `[a, b + δ]`. -/
private theorem sum_lintegral_Ioc_add_le {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    {a b δ : ℝ} (hx : ∀ i ∈ s, x i ∈ Set.Icc a b)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ |x i - x j|) (g : ℝ → ℝ≥0∞) :
    ∑ i ∈ s, ∫⁻ t in Set.Ioc (x i) (x i + δ), g t ≤ ∫⁻ t in Set.Icc a (b + δ), g t := by
  have hd : (↑s : Set ι).PairwiseDisjoint (fun i ↦ Set.Ioc (x i) (x i + δ)) := by
    intro i hi j hj hij
    rcases le_abs.mp (hsep i hi j hj hij) with h | h
    · exact (Set.Ioc_disjoint_Ioc_of_le (by linarith)).symm
    · exact Set.Ioc_disjoint_Ioc_of_le (by linarith)
  rw [← lintegral_biUnion_finset hd (fun _ _ ↦ measurableSet_Ioc)]
  exact lintegral_mono_set (iUnion₂_subset fun i hi ↦
    Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc (hx i hi).1 (add_le_add_left (hx i hi).2 δ)))

/-- Sampling a `C¹` curve at points of `[a, b]` with mutual distances at least `δ > 0`
costs at most the value and derivative energies on `[a, b + δ]`, with coefficients
`2 / δ` and `2 * δ` respectively. The curve need not be regular outside that interval. -/
theorem sum_norm_sq_le_integral_of_separated {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset ι) (x : ι → ℝ) {a b δ : ℝ} (hδ : 0 < δ)
    (hx : ∀ i ∈ s, x i ∈ Set.Icc a b)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ |x i - x j|)
    {f : ℝ → E} (hf : ContDiffOn ℝ 1 f (Set.Icc a (b + δ))) :
    ∑ i ∈ s, ‖f (x i)‖ ^ 2 ≤
      (2 / δ) * (∫ t in Set.Icc a (b + δ), ‖f t‖ ^ 2) +
        (2 * δ) * (∫ t in Set.Icc a (b + δ), ‖deriv f t‖ ^ 2) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp only [Finset.sum_empty]
    exact add_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))
      (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))
  have hab : a < b + δ := by linarith [(hx i hi).1, (hx i hi).2]
  have hd : IntegrableOn (fun t ↦ ‖deriv f t‖ ^ 2) (Set.Icc a (b + δ)) := by
    have hc := (hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).norm.pow 2
    rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Icc]
    refine (hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun ?_ measurableSet_Ioo
    intro t ht
    simp only [Pi.pow_apply, derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  have h₀ : IntegrableOn (fun t ↦ ‖f t‖ ^ 2) (Set.Icc a (b + δ)) :=
    (hf.continuousOn.norm.pow 2).integrableOn_Icc
  have hlocal (j) (hj : j ∈ s) :=
    TauCeti.ofReal_mul_eNorm_sq_le_lintegral_eNorm_sq_add_lintegral_eNorm_deriv_sq
      (hf.mono (Set.Icc_subset_Icc (hx j hj).1 (add_le_add_left (hx j hj).2 δ)))
      (t := x j) (Set.left_mem_Icc.mpr (le_add_of_nonneg_right hδ.le))
  simp only [add_sub_cancel_left, ← restrict_Ioc_eq_restrict_Icc] at hlocal
  have hsum := Finset.sum_le_sum hlocal
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, mul_assoc] at hsum
  have hbound : _ ≤ 2 * (∫⁻ t in Set.Icc a (b + δ), ‖f t‖ₑ ^ 2) +
      2 * (ENNReal.ofReal δ ^ 2 * ∫⁻ t in Set.Icc a (b + δ), ‖deriv f t‖ₑ ^ 2) :=
    hsum.trans (by gcongr <;> apply sum_lintegral_Ioc_add_le s x hx hsep)
  simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)] at hbound
  rw [← ofReal_integral_eq_lintegral_ofReal h₀ (.of_forall fun _ ↦ sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hd (.of_forall fun _ ↦ sq_nonneg _)] at hbound
  have hreal := ENNReal.toReal_mono (by finiteness) hbound
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at hreal
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top),
    ENNReal.toReal_ofReal (sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)] at hreal
  apply ((le_div_iff₀' hδ).mpr hreal).trans_eq
  field_simp

end Finset
