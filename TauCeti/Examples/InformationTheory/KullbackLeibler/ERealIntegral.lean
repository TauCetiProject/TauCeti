/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.InformationTheory.KullbackLeibler.ERealIntegral
import TauCeti.InformationTheory.KullbackLeibler.Bernoulli
import TauCeti.MeasureTheory.Integral.EReal.Log.LikelihoodRatio

/-!
# Examples: the relative entropy of a coin as an extended integral

Let `μ` be the law of a coin that always shows `false` and `ν` the law of a fair coin.

* `μ ≪ ν`, and the extended integral of the log-likelihood ratio `llr μ ν` against `μ` is `log 2`.
* `ν` is not absolutely continuous with respect to `μ`, and the extended integral of `-log (dμ/dν)`
  against `ν` is `⊤`: the density `dμ/dν` vanishes at `true`, which has mass `1 / 2`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory unitInterval

namespace TauCeti.Examples

/-- The law of a coin that always shows `false` is absolutely continuous with respect to the law of
a fair coin, and its relative entropy is `log 2`. -/
private theorem klDiv_bernoulliMeasure_zero_half :
    klDiv (bernoulliMeasure true false (0 : I)) (bernoulliMeasure true false ⟨1 / 2, by norm_num⟩) =
      ENNReal.ofReal (Real.log 2) := by
  have h := klDiv_bernoulliMeasure (x := true) (y := false) (measurableSet_singleton true)
    (by simp) (by simp) (a := 0) (b := 1 / 2) (by simp) (by norm_num)
  have hlog : klBin 0 (1 / 2) = Real.log 2 := by
    rw [klBin_zero_left, ← Real.log_inv]
    norm_num
  rwa [hlog] at h

/-- The extended integral of the log-likelihood ratio of a deterministic coin against a fair one is
`log 2`. -/
theorem erealIntegral_llr_bernoulliMeasure_zero_half :
    erealIntegral (bernoulliMeasure true false (0 : I)) (fun x ↦
      (llr (bernoulliMeasure true false (0 : I))
        (bernoulliMeasure true false ⟨1 / 2, by norm_num⟩) x : EReal)) = Real.log 2 := by
  have hac := (klDiv_ne_top_iff.1 (klDiv_bernoulliMeasure_zero_half ▸ ENNReal.ofReal_ne_top)).1
  rw [← coe_klDiv_eq_erealIntegral_llr hac (by simp), klDiv_bernoulliMeasure_zero_half,
    EReal.coe_ennreal_ofReal, max_eq_left (Real.log_nonneg one_le_two)]

/-- The extended integral of `-log (dμ/dν)` against the law `ν` of a fair coin is `⊤` for the law
`μ` of a coin that always shows `false`, although `μ ≪ ν`. -/
theorem erealIntegral_neg_log_rnDeriv_bernoulliMeasure_half_zero :
    erealIntegral (bernoulliMeasure true false (⟨1 / 2, by norm_num⟩ : I)) (fun x ↦
      -ENNReal.log ((bernoulliMeasure true false (0 : I)).rnDeriv
        (bernoulliMeasure true false ⟨1 / 2, by norm_num⟩) x)) = ⊤ := by
  refine erealIntegral_neg_log_rnDeriv_eq_top fun hac ↦ ?_
  have h : bernoulliMeasure true false (⟨1 / 2, by norm_num⟩ : I) {true} = 0 := hac (by simp)
  simp [← NNReal.coe_eq_zero] at h

end TauCeti.Examples
