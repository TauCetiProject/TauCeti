/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Probability.Distributions.BetaBinomial.Basic
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Distributions.Binomial.Mixture

/-!
# The beta limit of beta-binomial frequencies

A beta-binomial count with `n` trials and shapes `a`, `b` counts the successes in `n` trials with
a random success probability of law `Beta(a, b)`. Its frequency of successes, the count divided by
`n`, therefore converges in distribution to the law `Beta(a, b)` as `n → ∞`.

## Main statements

* `ProbabilityTheory.HasLaw.tendstoInDistribution_betaBinomialMeasure`: beta-binomial
  frequencies converge in distribution to the beta law with the same shapes.

## References

* N. L. Johnson, A. W. Kemp, S. Kotz, *Univariate Discrete Distributions*, 3rd ed., Wiley,
  2005, Chapter 6.
-/

public section

open Filter MeasureTheory Set TauCeti.Probability

namespace ProbabilityTheory

/-- **The beta limit of beta-binomial frequencies.** If `X n` has the beta-binomial law with `n`
trials and shapes `a`, `b`, then `X n / n` converges in distribution to any random variable `Z`
with law `Beta(a, b)`. -/
theorem HasLaw.tendstoInDistribution_betaBinomialMeasure {a b : ℝ} {Ω : ℕ → Type*}
    {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ∀ n, Ω n → ℕ} {Z : Ω' → ℝ} (hZ : HasLaw Z (betaMeasure a b) P')
    (hX : ∀ n, HasLaw (X n) (betaBinomialMeasure n a b) (P n)) :
    TendstoInDistribution (fun n ω ↦ (X n ω : ℝ) / n) atTop Z P P' := by
  -- The shapes are positive, since otherwise the beta-binomial laws vanish.
  obtain ⟨ha, hb⟩ : 0 < a ∧ 0 < b := by
    by_contra h
    have := (hX 0).isProbabilityMeasure_iff.1 inferInstance
    exact IsProbabilityMeasure.ne_zero _ (betaBinomialMeasure_eq_zero_of_invalid h 0)
  have hproj : Measurable (projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc.measurable
  have hZ' := hproj.comp_aemeasurable hZ.aemeasurable
  -- The success probability is almost surely in `[0, 1]`, so the projection does not change it.
  refine (tendstoInDistribution_div_of_hasLaw_bind_binomial (fun n ↦ ?_) hZ').congr'
    (fun n : ℕ ↦ (measurable_from_nat (f := fun k : ℕ ↦ (k : ℝ) / n)).comp_aemeasurable
      (hX n).aemeasurable) (.of_forall fun n ↦ .rfl) ?_
  · have hn : Measurable fun p : ℝ ↦ binomial n (projIcc 0 1 zero_le_one p) := by fun_prop
    have h := hX n
    rwa [betaBinomialMeasure_eq_bind ha hb, ← hZ.map_eq,
      Measure.bind_map hZ.aemeasurable hn.aemeasurable] at h
  · filter_upwards [ae_of_ae_map hZ.aemeasurable (hZ.map_eq ▸ ae_mem_Ioo_betaMeasure a b)]
      with ω hω
    simp [projIcc_of_mem zero_le_one ⟨hω.1.le, hω.2.le⟩]

end ProbabilityTheory
