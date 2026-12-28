/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LocalLimit.Stable.LargestProbability
import TauCeti.MeasureTheory.Measure.Map.Basic
import TauCeti.Probability.CentralLimitTheorem.SlowVariation
import TauCeti.Probability.Distributions.Cauchy.CharFun
import TauCeti.Probability.Distributions.Cauchy.PDF
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.CharFun
import TauCeti.Probability.Distributions.Stable.Classification
import TauCeti.Probability.Distributions.Stable.NormalAttraction

/-!
# The largest probability of an interval in a stable domain of attraction: examples

* For integer summands in the domain of attraction of any stable law, `max_k P(S n = k)` has the
  exact order `1 / a n`.
* For nonlattice summands, atoms or not, `a n max_x P(S n = x) → 0`.
* For integer summands in the domain of normal attraction of a stable law of index `α`, the limit of
  `n ^ (1 / α) max_k P(S n = k)` is the span times the largest value of the stable density.
* For integer summands with infinite variance and tails `P(|X 0| > x) ∼ v / x²`, the scale is
  `√(n log n)` and the limit is `d / √(2πv)`.
* For standard Cauchy summands, `n sup_x P(x ≤ S n ≤ x + h) → h / π`.
-/

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Filter Set
open scoped NNReal Topology

namespace TauCeti.Examples.LocalLimitStableLargestProbability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- For integer summands in the domain of attraction of a law that is not a point mass, the largest
probability of a value lies between two positive constants times `1 / a n`, for large `n`. -/
example [IsProbabilityMeasure P] {X : ℕ → Ω → ℤ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {c : ℤ} {d : ℕ}
    (hspan : (P.map (X 0)).HasMaximalSpan c d) {a b : ℕ → ℝ} (ha : ∀ᶠ n in atTop, 0 < a n)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : ¬ IsDegenerate ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, (X i ω : ℝ) - b n) / a n)
      atTop id (fun _ ↦ P) ν) :
    ∃ C₁ > 0, ∃ C₂, ∀ᶠ n in atTop,
      a n * ⨆ k : ℤ, P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} ∈ Icc C₁ C₂ := by
  have hcast : Measurable (Int.cast : ℤ → ℝ) := measurable_of_countable _
  obtain ⟨α, -, hνα, -⟩ :=
    (hindep.comp _ fun _ ↦ hcast).exists_eq_stableMeasure_of_tendstoInDistribution
      (fun i ↦ (hident i).comp hcast) ha hν hconv
  have hlim := hindep.tendsto_mul_iSup_measureReal_intCast_sum_mem_Icc hident hspan ha hν hconv
    le_rfl
  simp only [add_zero, Icc_self, mem_singleton_iff, zero_div, Nat.floor_zero, Nat.cast_zero,
    zero_add, mul_one, Measure.iSup_measureReal_comp_eq _ _ Int.cast_injective] at hlim
  have hpos : 0 < d * ⨆ y, ν.charFunDensity y :=
    mul_pos (Nat.cast_pos.2 hspan.pos)
      (Measure.iSup_charFunDensity_pos hνα.isStableLaw.integrable_charFun)
  exact ⟨_, half_pos hpos, _, hlim.eventually (Icc_mem_nhds (half_lt_self hpos) (lt_add_one _))⟩

/-- For nonlattice summands the largest probability of a single value is of smaller order than
`1 / a n`, even if the law of the summands has atoms. -/
example [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hlattice : ¬ (P.map (X 0)).IsLatticeLaw)
    {a b : ℕ → ℝ} (ha : ∀ᶠ n in atTop, 0 < a n) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ¬ IsDegenerate ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) :
    Tendsto (fun n ↦ a n * ⨆ x, P.real {ω | ∑ i ∈ Finset.range n, X i ω = x}) atTop (𝓝 0) := by
  simpa using hindep.tendsto_mul_iSup_measureReal_sum_mem_Icc hident hlattice ha hν hconv le_rfl

/-- For integer summands of maximal span `d` whose characteristic function agrees at the origin with
that of a stable law of index `α`, up to `o(|t| ^ α)`, the largest probability of a value is of
order `n ^ (-1 / α)`, with the span times the largest value of the stable density as constant. -/
example {α β m : ℝ} {s : ℝ≥0} {X : ℕ → Ω → ℤ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {c : ℤ} {d : ℕ}
    (hspan : (P.map (X 0)).HasMaximalSpan c d) (hs : 0 < s)
    (hφ : (fun t ↦ charFun (P.map fun ω ↦ (X 0 ω : ℝ)) t - charFun (stableMeasure α β s m) t)
      =o[𝓝 0] fun t ↦ |t| ^ α) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ α⁻¹ *
        ⨆ k : ℤ, P.real {ω | ∑ i ∈ Finset.range n, X i ω = k}) atTop
      (𝓝 (d * ⨆ y, stablePDFReal α β s m y)) := by
  have := hindep.isProbabilityMeasure
  have hcast : Measurable (Int.cast : ℤ → ℝ) := measurable_of_countable _
  have hident' (i : ℕ) := (hident i).comp hcast
  have := (Measure.isProbabilityMeasure_map_iff (hident' 0).aemeasurable_fst).2 inferInstance
  obtain ⟨hα, hβ⟩ := mem_Ioc_and_abs_le_one_of_isLittleO_sub_charFun_stableMeasure (by simp) hφ
  have := isProbabilityMeasure_stableMeasure hα hβ s m
  have hlim := hindep.tendsto_mul_iSup_measureReal_intCast_sum_mem_Icc hident hspan
    ((eventually_gt_atTop 0).mono fun n hn ↦ by positivity) (not_isDegenerate_stableMeasure hs m)
    ((hindep.comp _ fun _ ↦ hcast).tendstoInDistribution_of_isLittleO_sub_charFun_stableMeasure
      hident' hφ) le_rfl
  simpa [← Int.cast_sum, Measure.iSup_measureReal_comp_eq _ _ Int.cast_injective,
    stablePDFReal_def] using hlim

/-- For integer summands of maximal span `d` with `x² P(|X 0| > x) → v > 0`, whose variance is
infinite, `√(n log n) max_k P(S n = k) → d / √(2πv)`. -/
example {X : ℕ → Ω → ℤ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {c : ℤ} {d : ℕ} (hspan : (P.map (X 0)).HasMaximalSpan c d) {v : ℝ≥0} (hv : v ≠ 0)
    (htail : Tendsto (fun x : ℝ ↦ x ^ 2 * P.real {ω | x < |(X 0 ω : ℝ)|}) atTop (𝓝 v)) :
    Tendsto (fun n : ℕ ↦ √(n * Real.log n) *
        ⨆ k : ℤ, P.real {ω | ∑ i ∈ Finset.range n, X i ω = k}) atTop
      (𝓝 (d / √(2 * Real.pi * v))) := by
  have := hindep.isProbabilityMeasure
  have hcast : Measurable (Int.cast : ℤ → ℝ) := measurable_of_countable _
  have ha : ∀ᶠ n : ℕ in atTop, 0 < √(n * Real.log n) := by
    filter_upwards [eventually_gt_atTop 1] with n hn
    have := Real.log_pos (Nat.one_lt_cast.2 hn)
    positivity
  have hlim := hindep.tendsto_mul_iSup_measureReal_intCast_sum_mem_Icc hident hspan ha
    (isStableLawWithIndex_two_gaussianReal 0 hv).not_isDegenerate
    ((hindep.comp _ fun _ ↦ hcast).tendstoInDistribution_gaussianReal_of_tendsto_sq_mul_tail
      (fun i ↦ (hident i).comp hcast) htail) le_rfl
  simpa [← Int.cast_sum, Measure.iSup_measureReal_comp_eq _ _ Int.cast_injective,
    charFunDensity_gaussianReal, iSup_gaussianPDFReal, div_eq_mul_inv] using hlim

/-- For standard Cauchy summands `n sup_x P(x ≤ S n ≤ x + h) → h / π`, where `1 / π` is the largest
value of the standard Cauchy density. -/
example {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (cauchyMeasure 0 1) P)
    {h : ℝ} (hh : 0 ≤ h) :
    Tendsto (fun n : ℕ ↦ n * ⨆ x, P.real {ω | ∑ i ∈ Finset.range n, X i ω ∈ Icc x (x + h)}) atTop
      (𝓝 (h / Real.pi)) := by
  have := hindep.isProbabilityMeasure
  have hident (i : ℕ) : IdentDistrib (X i) (X 0) P P := (hlaw i).identDistrib (hlaw 0)
  have hstable := isStableLawWithIndex_one_cauchyMeasure 0 one_ne_zero
  have hconv : TendstoInDistribution (fun (n : ℕ) ω ↦ (∑ i ∈ Finset.range n, X i ω - 0) / n) atTop
      id (fun _ ↦ P) (cauchyMeasure 0 1) := by
    simpa using hindep.tendstoInDistribution_of_hasLaw_cauchyMeasure hlaw
  simpa [charFunDensity_cauchyMeasure, iSup_cauchyPDFReal, div_eq_mul_inv] using
    hindep.tendsto_mul_iSup_measureReal_sum_mem_Icc hident
      ((hlaw 0).map_eq ▸ hstable.isStableLaw.not_isLatticeLaw)
      ((eventually_gt_atTop 0).mono fun n hn ↦ Nat.cast_pos.2 hn) hstable.not_isDegenerate hconv hh

end TauCeti.Examples.LocalLimitStableLargestProbability
