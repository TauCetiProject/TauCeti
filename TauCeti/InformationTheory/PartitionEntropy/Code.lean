/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.ConditionalLabelEntropy.Countable
import TauCeti.Data.ENNReal.NatCastDiv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.InformationTheory.ConditionalLabelEntropy.AtomComparison

/-!
# Finite entropy of a variable-length observation

A subprobability weight on labels bounds their entropy by the integral
of the information of the observed weight. We apply this bound to labels
of variable depth. Suppose there are at most `d^(n+1)` possible observations at depth `n`.
A geometric comparison law proves that the entropy is finite when
the depth is integrable. This also applies to local mesh labels.

See Margulis and Tomanov, *Invariant measures for actions of unipotent
groups over local fields on homogeneous spaces* (1994), §9.3.
-/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace TauCeti

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [Countable Z] [MeasurableSingletonClass Z] {μ : Measure X} [IsProbabilityMeasure μ]

/-- If the weights `w` sum to at most one, the entropy of `b` is at most
`∫⁻ x, atomInformation (w (b x)) ∂μ`, the expected information of the observed weight. -/
theorem countablePartitionEntropy_le_lintegral_atomInformation {b : X → Z} (hb : Measurable b)
    {w : Z → ℝ≥0∞} (hs : ∑' z, w z ≤ 1) :
    TauCeti.countablePartitionEntropy μ b ≤ ∫⁻ x, atomInformation (w (b x)) ∂μ := by
  by_cases ht : (∫⁻ x, atomInformation (w (b x)) ∂μ) = ∞
  · exact ht.symm ▸ le_top
  have hr : ∫⁻ x, w (b x) / μ (b ⁻¹' {b x}) ∂μ ≤ 1 := by
    rw [← lintegral_map (f := fun z ↦ w z / μ (b ⁻¹' {z})) (measurable_of_countable _) hb,
      lintegral_countable']
    refine le_trans (tsum_le_tsum fun z ↦ ?_) hs
    rw [Measure.map_apply hb (measurableSet_singleton _)]
    rw [mul_comm]
    exact ENNReal.mul_div_le
  rw [← lintegral_atomInformation_eq_countablePartitionEntropy hb]
  exact (lintegral_atomInformation_le_and_eq_iff
    ((measurable_of_countable fun z ↦ μ (b ⁻¹' {z})).comp hb).aemeasurable
    ((measurable_of_countable w).comp hb).aemeasurable
    (Eventually.of_forall fun _ ↦ prob_le_one)
    hr ht).1

variable {β : ℕ → Type*} [∀ n, Fintype (β n)]

private theorem geometric_code_sum {d : ℕ}
    (h : ∀ n, Fintype.card (β n) ≤ d ^ (n + 1)) :
    ∑' p : Σ n, β n, ((2 : ℝ≥0∞)⁻¹ * (d : ℝ≥0∞)⁻¹) ^ (p.1 + 1) ≤ 1 := by
  rw [tsum_sigma']
  have hsum : ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (n + 1) = 1 := by
    simp_rw [pow_succ]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  refine le_trans (tsum_le_tsum fun n ↦ ?_) hsum.le
  dsimp only
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow]
  rw [mul_left_comm]
  exact mul_le_of_le_one_right' (ENNReal.natCast_mul_inv_pow_le_one (h n))

/-- An integrable depth yields finite entropy when the number of labels
at each depth is at most exponential. -/
theorem countablePartitionEntropy_ne_top_of_depth
    [MeasurableSpace (Σ n, β n)] [MeasurableSingletonClass (Σ n, β n)]
    {d : ℕ} (h : ∀ n, Fintype.card (β n) ≤ d ^ (n + 1))
    {b : X → Σ n, β n} (hb : Measurable b)
    (hl : (∫⁻ x, ((b x).1 : ℝ≥0∞) ∂μ) ≠ ∞) :
    TauCeti.countablePartitionEntropy μ b ≠ ∞ := by
  let r : ℝ≥0∞ := 2⁻¹ * (d : ℝ≥0∞)⁻¹
  have hr : r ≠ 0 := mul_ne_zero (by norm_num) (ENNReal.inv_ne_zero.mpr (by simp))
  have hm : Measurable fun x ↦ ((b x).1 : ℝ≥0∞) :=
    (measurable_of_countable fun p : Σ n, β n ↦ (p.1 : ℝ≥0∞)).comp hb
  apply ne_top_of_le_ne_top _ (countablePartitionEntropy_le_lintegral_atomInformation hb
    (w := fun p ↦ r ^ (p.1 + 1)) (geometric_code_sum h))
  simp_rw [atomInformation_pow, Nat.cast_add, Nat.cast_one]
  have hm' : Measurable fun x ↦ ((b x).1 : ℝ≥0∞) + 1 := hm.add measurable_const
  rw [lintegral_const_mul _ hm', lintegral_add_left hm,
    lintegral_const, measure_univ, one_mul]
  exact ENNReal.mul_ne_top (mt atomInformation_eq_top_iff.mp hr)
    (ENNReal.add_ne_top.mpr ⟨hl, by simp⟩)

end TauCeti
