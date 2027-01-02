/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LargeDeviations.LegendreRate
import TauCeti.Probability.LargeDeviations.Cramer.LowerBound
import TauCeti.Probability.LargeDeviations.GartnerEllis.Basic

/-!
# Cramér's theorem in finite dimension

Let `ν` be a probability law on a finite-dimensional real inner product space `E` whose
exponential moments `∫ exp ⟪t, x⟫ dν(x)` are finite for all `t` near `0`. The laws
`ν.sampleMeanLaw n` of the means of `n + 1` independent observations from `ν` satisfy the large
deviation principle at the inverse speed `(n + 1)⁻¹`, and the Cramér rate `legendreRate ν.logMGF`
is a good rate function. The rate is convex, by
`TauCeti.Probability.convex_epigraph_legendreRate`. The theorem is stated for every measure of
total mass at most `1`.

The lower bound for open sets needs no moment assumption
(`MeasureTheory.Measure.neg_biInf_legendreRate_le_liminf_sampleMeanLaw`). The upper bound for closed
sets is the Gärtner–Ellis upper bound, as the normalized logarithmic moment generating function of
`ν.sampleMeanLaw n` is `ν.logMGF` for every `n`. On `E = ℝ` the principle holds with no moment
assumption, but the rate need not be good (`MeasureTheory.Measure.hasLDP_sampleMeanLaw_real`).

## Main results

* `MeasureTheory.Measure.hasLDP_sampleMeanLaw`: Cramér's theorem in finite dimension.

## References

* A. Dembo and O. Zeitouni, *Large Deviations Techniques and Applications*, second edition,
  Springer, 1998, Theorem 2.2.30, p. 36, for laws with all exponential moments finite, and
  Corollary 6.1.6, p. 253, for exponential moments finite near `0`.
* O. Kallenberg, *Foundations of Modern Probability*, third edition, Springer, 2021,
  Theorem 24.5, p. 534.
* R. S. Ellis, *Entropy, Large Deviations, and Statistical Mechanics*, Springer, 1985,
  Theorem II.4.1, pp. 37–38.
-/

public section

open Filter Topology MeasureTheory Set TauCeti.Probability
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

/-- **Cramér's theorem in finite dimension.** Let `ν` be a measure of total mass at most `1` on a
finite-dimensional real inner product space, with `ν.logMGF t < ⊤` for all `t` in a neighbourhood
of `0`. Then the Cramér rate `legendreRate ν.logMGF` is a good rate function, and the measures
`ν.sampleMeanLaw n`, for a probability law `ν` the laws of the means of `n + 1` independent
observations, satisfy the large deviation principle with this rate at the inverse speed
`(n + 1)⁻¹`. -/
theorem hasLDP_sampleMeanLaw {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ν : Measure E}
    (hν : ν univ ≤ 1) (h0 : (0 : E) ∈ interior {t | ν.logMGF t < ⊤}) :
    IsGoodRateFunction (legendreRate ν.logMGF) ∧
      HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0)⁻¹) ν.sampleMeanLaw
        (legendreRate ν.logMGF) := by
  have : IsFiniteMeasure ν := ⟨hν.trans_lt ENNReal.one_lt_top⟩
  have hε : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  refine ⟨isGoodRateFunction_legendreRate_logMGF ν h0, lowerSemicontinuous_legendreRate _,
    fun _ hG ↦ neg_biInf_legendreRate_le_liminf_sampleMeanLaw hG, fun _ hF ↦
      limsup_coe_mul_log_measure_le_legendreRate_of_isClosed hε (.of_forall fun n ↦ by positivity)
        (fun t ↦ ?_) (by simpa using ENNReal.log_monotone hν) h0 hF⟩
  simp only [coe_mul_log_lintegral_exp_div_sampleMeanLaw, limsup_const, le_refl]

end MeasureTheory.Measure
