/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.InformationTheory.JensenShannon.BinaryEntropy
import TauCeti.InformationTheory.KullbackLeibler.Bernoulli
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Worked examples: the Jensen–Shannon divergence

These examples check the conventions of `TauCeti.jensenShannon`, which uses the natural logarithm
and weights the first measure by `α`.

* For `α ≤ 1`, the Dirac masses at two distinct points of a measurable space that separates points
  have divergence the binary entropy of `α`, the largest possible value for probability measures.
  For `α = 1 / 2` it is `log 2`.
* For `α = 1 / 2`, the Bernoulli measures with success probabilities `1 / 2` and `1 / 4` have
  divergence `(1 / 4) log (16 / 15) + (1 / 8) log (2 / 3) + (3 / 8) log (6 / 5)`, about `0.0338`.
  Their mixture is the Bernoulli measure with success probability `3 / 8`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Set TauCeti unitInterval
open scoped ENNReal NNReal

namespace TauCeti.JensenShannonExamples

/-- The Dirac masses at two distinct points have Jensen–Shannon divergence the binary entropy of the
weight, on any measurable space that separates points. -/
theorem jensenShannon_dirac_of_ne {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.SeparatesPoints X] {α : ℝ≥0} (hα : α ≤ 1) {x y : X} (hxy : x ≠ y) :
    jensenShannon α (.dirac x) (.dirac y) = ENNReal.ofReal (binEntropy α) := by
  rcases eq_zero_or_pos α with rfl | hα0
  · simp
  rcases hα.eq_or_lt with rfl | hα1
  · simp
  rw [jensenShannon_eq_binEntropy_iff hα0 hα1]
  obtain ⟨s, hs, hxs, hys⟩ := MeasurableSpace.exists_measurableSet_of_ne hxy
  exact ⟨sᶜ, hs.compl, by simp [hs.compl, hxs], by simp [hs, hys]⟩

/-- For equal weights, distinct Dirac masses have Jensen–Shannon divergence `log 2`. -/
example : jensenShannon (1 / 2) (.dirac true) (.dirac false) = ENNReal.ofReal (log 2) := by
  rw [jensenShannon_dirac_of_ne (by norm_num) (by decide)]
  simp

/-- For equal weights, the Jensen–Shannon divergence of the Bernoulli measures with success
probabilities `1 / 2` and `1 / 4` is
`(1 / 4) log (16 / 15) + (1 / 8) log (2 / 3) + (3 / 8) log (6 / 5)`. -/
example : jensenShannon (1 / 2) (bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩)
      (bernoulliMeasure true false ⟨1 / 4, by norm_num, by norm_num⟩) =
    ENNReal.ofReal (1 / 4 * log (16 / 15) + 1 / 8 * log (2 / 3) + 3 / 8 * log (6 / 5)) := by
  have hkl {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Ioo 0 1) := klDiv_bernoulliMeasure
    (measurableSet_singleton true) (mem_singleton true) (by simp : false ∉ {true}) ha hb
  -- The equal mixture is the Bernoulli measure with success probability `3 / 8`.
  have hmix := (Probability.bernoulliMeasure_eq_smul_add_smul true false
    (p := ⟨1 / 2, by norm_num, by norm_num⟩) (q := ⟨1 / 4, by norm_num, by norm_num⟩)
    (r := ⟨3 / 8, by norm_num, by norm_num⟩) (s := 1 / 2) (t := 1 - 1 / 2)
    (add_tsub_cancel_of_le (by norm_num)) (by norm_num [NNReal.coe_sub])).symm
  rw [jensenShannon_def, hmix, hkl _ (by norm_num), hkl _ (by norm_num)]
  have hhalf : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_coe_nnreal]; simp
  have hhalf' : ((1 - 1 / 2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [← hhalf, tsub_eq_of_eq_add (add_halves (1 : ℝ≥0)).symm]
  rw [hhalf, hhalf', ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (klBin_nonneg (by norm_num) (by norm_num)))
      (mul_nonneg (by norm_num) (klBin_nonneg (by norm_num) (by norm_num))), klBin_def, klBin_def]
  have hlog : log (16 / 15) = log (4 / 3) + log (4 / 5) := by
    rw [← log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hlog]
  norm_num
  ring_nf

end TauCeti.JensenShannonExamples
