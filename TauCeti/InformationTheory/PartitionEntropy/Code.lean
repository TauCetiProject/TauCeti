/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.ConditionalLabelEntropy.Countable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.InformationTheory.ConditionalLabelEntropy.AtomComparison

/-!
# Finite entropy of a variable-length observation

Suppose there are at most `d^(n+1)` possible observations at depth `n`.
A geometric comparison law bounds the entropy by a constant times the
mean of one plus the depth. This also applies to local mesh labels.

See Margulis and Tomanov, *Invariant measures for actions of unipotent
groups over local fields on homogeneous spaces* (1994), §9.3.
-/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace TauCeti

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [Countable Z] [MeasurableSingletonClass Z] {μ : Measure X} [IsProbabilityMeasure μ]

/-- A subprobability cost bounds the entropy of the observed label. -/
theorem countablePartitionEntropy_le_information {b : X → Z} (hb : Measurable b)
    {w : Z → ℝ≥0∞} (hs : ∑' z, w z ≤ 1) :
    TauCeti.countablePartitionEntropy μ b ≤ ∫⁻ x, atomInformation (w (b x)) ∂μ := by
  by_cases ht : (∫⁻ x, atomInformation (w (b x)) ∂μ) = ∞
  · exact ht.symm ▸ le_top
  have hr : ∫⁻ x, w (b x) / μ (b ⁻¹' {b x}) ∂μ ≤ 1 := by
    let f (z : Z) := w z / μ (b ⁻¹' {z})
    change (∫⁻ x, f (b x) ∂μ) ≤ 1
    rw [← lintegral_map (measurable_of_countable f) hb, lintegral_countable']
    refine le_trans (tsum_le_tsum fun z ↦ ?_) hs
    rw [Measure.map_apply hb (measurableSet_singleton _)]
    unfold f
    rw [mul_comm]
    exact ENNReal.mul_div_le
  rw [← lintegral_atomInformation_eq_countablePartitionEntropy hb]
  exact (lintegral_atomInformation_le_and_eq_iff
    ((measurable_of_countable fun z ↦ μ (b ⁻¹' {z})).comp hb).aemeasurable
    ((measurable_of_countable w).comp hb).aemeasurable
    (Eventually.of_forall fun _ ↦ prob_le_one)
    hr ht).1

/-- Raising an atom weight to a natural power multiplies its information by that power. -/
theorem atomInformation_pow (q : ℝ≥0∞) (n : ℕ) :
    atomInformation (q ^ n) = atomInformation q * n := by
  by_cases hq : q = 0
  · subst q
    cases n with
    | zero => simp
    | succ n =>
      rw [zero_pow (Nat.succ_ne_zero n), atomInformation_zero, ENNReal.top_mul (by positivity)]
  rw [atomInformation_of_ne_zero (pow_ne_zero n hq), atomInformation_of_ne_zero hq,
    ENNReal.toReal_pow, Real.log_pow, ← mul_neg, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast, mul_comm]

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
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow,
    mul_left_comm]
  apply mul_le_of_le_one_right'
  rw [← ENNReal.inv_pow]
  refine le_trans (mul_le_mul_left ?_ _) (ENNReal.mul_inv_le_one _)
  exact_mod_cast h n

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
  apply ne_top_of_le_ne_top _ (countablePartitionEntropy_le_information hb
    (w := fun p ↦ r ^ (p.1 + 1)) (geometric_code_sum h))
  simp_rw [atomInformation_pow, Nat.cast_add, Nat.cast_one]
  have hm' : Measurable fun x ↦ ((b x).1 : ℝ≥0∞) + 1 := hm.add measurable_const
  rw [lintegral_const_mul _ hm', lintegral_add_left hm,
    lintegral_const, measure_univ, one_mul]
  exact ENNReal.mul_ne_top (mt atomInformation_eq_top_iff.mp hr)
    (ENNReal.add_ne_top.mpr ⟨hl, by simp⟩)

end TauCeti
