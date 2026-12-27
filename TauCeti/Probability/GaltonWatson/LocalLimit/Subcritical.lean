/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.LocalLimit.DomainOfAttraction
import TauCeti.Analysis.Asymptotics.RegularVariation.LocalEstimate
import TauCeti.Analysis.Asymptotics.RegularVariation.Sequence
import TauCeti.Probability.Distributions.Gaussian.LocalEstimate
import TauCeti.Probability.GaltonWatson.SeveralAncestors
import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Norming

/-!
# The total progeny of many subcritical Bienaymé–Galton–Watson trees

Let `ν` be an offspring law on `ℕ` of span `d` and of mean `m < 1`, and let `F_r` be a forest of `r`
independent Bienaymé–Galton–Watson (BGW) trees with offspring law `ν`. Its number of vertices
`|F_r|`, the total progeny of the Galton–Watson process started from `r` individuals, has mean
`r / (1 - m)`. The theorems of this file give its local behaviour around `r / (1 - m)` as `r → ∞`,
uniformly over all `n ≡ r (mod d)`:

* for an offspring law of variance `σ²`,
  `(√r / d) · P(|F_r| = n) - h((n - r / (1 - m)) / √r) → 0`, where `h` is the density of
  `N(0, σ² / (1 - m) ^ 3)`;
* if `(ξ 0 + ⋯ + ξ (n - 1) - n m) / a n`, for independent `ξ i` of law `ν`, converges in
  distribution to a stable law of index `α > 1` with density `g`, then with
  `κ = (1 - m) ^ (1 + 1 / α)`, `(a r / d) · P(|F_r| = n) - κ g(κ (n - r / (1 - m)) / a r) → 0`.

For a critical offspring law, `m = 1`, the total progeny is not concentrated: if the variance is
positive and finite, it is of the order of `r ^ 2`, see
`MeasureTheory.Measure.localLimit_bgwForestLaw_sum_vertexCount_levyPDFReal`.

## Proof

The estimates of `P(|F_r| = n)` as `n → ∞`, uniform in `r`, are known for all offspring means
(`MeasureTheory.Measure.localLimit_bgwForestLaw_sum_vertexCount` and
`ProbabilityTheory.iIndepFun.localLimit_bgwForestLaw_sum_vertexCount_of_tendstoInDistribution`).
Since `r` trees have at least `r` vertices,
`TauCeti.IsRegularlyVarying.eventually_forall_abs_mul_sub_rpow_mul_le` turns them into estimates as
`r → ∞`, uniform in `n`.

## Main results

* `MeasureTheory.Measure.localLimit_bgwForestLaw_sum_vertexCount_atTop_of_offspringMean_lt_one`: the
  estimate at the scale `√r`, for all subcritical offspring laws.
* In the namespace `ProbabilityTheory.iIndepFun`,
  `localLimit_bgwForestLaw_sum_vertexCount_atTop_of_tendstoInDistribution`: the estimate for
  offspring laws in the domain of attraction of a stable law of index `α > 1`.

## References

* I. Kortchemski, *A simple proof of Duquesne's theorem on contour processes of conditioned
  Galton–Watson trees*, Séminaire de Probabilités XLV (2013), Lemma 3 (i), p. 550, for the estimate
  as `n → ∞`, for critical offspring laws.
* I. A. Ibragimov and Yu. V. Linnik, *Independent and Stationary Sequences of Random Variables*,
  Wolters–Noordhoff, 1971, Theorem 4.2.1, p. 121, for the general local limit theorem in a stable
  domain of attraction, which applies to `|F_r|` as a sum of `r` independent numbers.
-/

public section

open Filter MeasureTheory Measure ProbabilityTheory TauCeti TauCeti.Probability
open scoped Topology

namespace MeasureTheory.Measure

/-- **The total progeny of many subcritical trees.** Let `ν` be an offspring law of span `d`, mean
`m < 1` and variance `σ²`, and let `F_r` be a forest of `r` independent BGW trees. Then, as
`r → ∞`, uniformly over the `n ≡ r (mod d)`,
`(√r / d) · P(|F_r| = n) - h((n - r / (1 - m)) / √r) → 0`, where `h` is the density of
`N(0, σ² / (1 - m) ^ 3)`. No second moment is assumed: if `ν` has infinite variance, then `σ² = 0`
by the convention of `variance`, and `h = 0`. For `ν = δ₀` the span is `0`, and both terms are
`0`. -/
theorem localLimit_bgwForestLaw_sum_vertexCount_atTop_of_offspringMean_lt_one (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (hν : ν.offspringMean < 1) :
    ∀ ε > 0, ∀ᶠ r : ℕ in atTop, ∀ n : ℕ, n ≡ r [MOD ν.offspringSpan] →
      |√(r : ℝ) / ν.offspringSpan * (bgwForestLaw ν r).real {F | ∑ i, (F i).vertexCount = n} -
        gaussianPDFReal 0 (Var[fun k : ℕ ↦ (k : ℝ); ν] / (1 - ∫ k, (k : ℝ) ∂ν) ^ 3).toNNReal
          ((n - r / (1 - ∫ k, (k : ℝ) ∂ν)) / √(r : ℝ))| ≤ ε := by
  have hm : 0 < 1 - ∫ k, (k : ℝ) ∂ν := by
    rw [sub_pos, integral_natCast_eq_toReal_lintegral, ← offspringMean_def, ← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal hν.ne_top ENNReal.one_ne_top).2 hν
  exact eventually_forall_abs_sqrt_mul_sub_gaussianPDFReal_le hm
    (fun r n _ hnr ↦ by
      rw [measureReal_def, bgwForestLaw_sum_vertexCount_eq_zero_of_lt ν hnr, ENNReal.toReal_zero])
    fun ε hε ↦ (localLimit_bgwForestLaw_sum_vertexCount ν ε hε).mono fun n hn r hr ↦ by
      convert hn r hr using 5
      ring

end MeasureTheory.Measure

namespace ProbabilityTheory.iIndepFun

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ν : Measure ℕ} {ξ : ℕ → Ω → ℕ} {a : ℕ → ℝ}
  {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- **The total progeny of many subcritical trees in a stable domain of attraction.** Let `ν` be an
offspring law of span `d`, let `ξ 0, ξ 1, …` be independent of law `ν`, and let `a n > 0` for large
`n`. Suppose that `(ξ 0 + ⋯ + ξ (n - 1) - n m) / a n` converges in distribution to a stable law `μ`
of index `α > 1`, where `m < 1`, and let `g` be the continuous density `Measure.charFunDensity μ` of
`μ`. Let `F_r` be a forest of `r` independent BGW trees, and let `κ = (1 - m) ^ (1 + 1 / α)`. Then,
as `r → ∞`, uniformly over the `n ≡ r (mod d)`,
`(a r / d) · P(|F_r| = n) - κ g(κ (n - r / (1 - m)) / a r) → 0`. -/
theorem localLimit_bgwForestLaw_sum_vertexCount_atTop_of_tendstoInDistribution
    (hindep : iIndepFun ξ P) (hlaw : ∀ i, HasLaw (ξ i) ν P) (ha : ∀ᶠ n in atTop, 0 < a n) {α m : ℝ}
    (hμ : IsStableLawWithIndex α μ) (hα : 1 < α) (hm : m < 1)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, (ξ i ω : ℝ) - n * m) / a n)
      atTop id (fun _ ↦ P) μ) :
    ∀ ε > 0, ∀ᶠ r : ℕ in atTop, ∀ n : ℕ, n ≡ r [MOD ν.offspringSpan] →
      |a r / ν.offspringSpan * (bgwForestLaw ν r).real {F | ∑ i, (F i).vertexCount = n} -
        (1 - m) ^ (1 + α⁻¹) *
          μ.charFunDensity ((1 - m) ^ (1 + α⁻¹) * ((n - r / (1 - m)) / a r))| ≤ ε := by
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := .of_discrete
  have hrv := (hindep.comp _ fun _ ↦ hcast).isRegularlyVarying_norming
    (fun i ↦ ((hlaw i).identDistrib (hlaw 0)).comp hcast) ha hμ hconv
  exact hrv.eventually_forall_abs_mul_sub_rpow_mul_le
    (by linarith [inv_pos.2 hμ.index_pos])
    (by simpa using hrv.isLittleO_rpow_of_natCeil (σ := 1) (inv_lt_one_of_one_lt₀ hα))
    (sub_pos.2 hm) continuous_charFunDensity tendsto_charFunDensity_cocompact
    (fun r n _ hnr ↦ by
      rw [measureReal_def, bgwForestLaw_sum_vertexCount_eq_zero_of_lt ν hnr, ENNReal.toReal_zero])
    fun ε hε ↦ (hindep.localLimit_bgwForestLaw_sum_vertexCount_of_tendstoInDistribution hlaw ha
      hμ.not_isDegenerate hconv ε hε).mono fun n hn r hr ↦ by
        convert hn r hr using 5
        ring

end ProbabilityTheory.iIndepFun
