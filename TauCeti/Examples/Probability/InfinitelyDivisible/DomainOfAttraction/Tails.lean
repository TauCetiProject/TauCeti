/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Tails
import TauCeti.Probability.Distributions.Stable.Operations
import TauCeti.Probability.Moments.Tail.Basic

/-!
# Tails of the summands and skewness of the limit: examples

The examples illustrate `TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Tails`.

* Let `ξ i` be independent copies of an offspring variable with values in `ℕ`, and let
  `(ξ 0 - 1 + ⋯ + ξ (n - 1) - 1) / a n` converge in distribution to a law that is not a point mass
  and has mean `0`. The density of the limit at `0`, which is the constant in the local limit
  theorem at `0`, is `t ^ (-1/α) / (α Γ(1 - 1/α)) > 0`.
* If `S n / n` converges in distribution to the standard Cauchy law, then
  `n P(X 0 > x n) → 1 / (π x)` for `x > 0`.
* If the limit is a normal law with positive variance, then `n P(X 0 > x a n) → 0` for `x > 0`.
* For the constant summands `X i = 1` with `a n = 1` and `b n = n` the limit is a point mass, and
  `n P(X 0 > x a n)` does not converge for `x < 1`.
-/

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Filter Set
open scoped NNReal Topology

namespace TauCeti.Examples.DomainOfAttractionTails

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The constant at `0` for critical offspring laws.** For a limit with mean `0` of the normalized
sums of the steps `ξ i - 1`, the density at `0` is explicit and positive. -/
example {ξ : ℕ → Ω → ℕ} {a : ℕ → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hindep : iIndepFun ξ P) (hident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    (ha : ∀ᶠ n in atTop, 0 < a n) (hν : ¬ IsDegenerate ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, ((ξ i ω : ℝ) - 1)) / a n) atTop
      id (fun _ ↦ P) ν) (hint : Integrable id ν) (hmean : ∫ x, x ∂ν = 0) :
    ∃ α ∈ Ioc (1 : ℝ) 2, IsStableLawWithIndex α ν ∧ ∃ t : ℝ, 0 < t ∧
      (∀ l, 0 ≤ l → cgf id ν (-l) = t * l ^ α) ∧
      ν.charFunDensity 0 = t ^ (-1 / α) / (α * Real.Gamma (1 - 1 / α)) ∧
      0 < ν.charFunDensity 0 := by
  have hstep : Measurable fun k : ℕ ↦ (k : ℝ) - 1 := measurable_from_top
  have hX := hindep.comp (fun _ k ↦ (k : ℝ) - 1) fun _ ↦ hstep
  have hXid i := (hident i).comp hstep
  have hconv' : TendstoInDistribution
      (fun n ω ↦ (∑ i ∈ Finset.range n, ((ξ i ω : ℝ) - 1) - 0) / a n) atTop id (fun _ ↦ P) ν := by
    simpa only [sub_zero] using hconv
  -- The steps are at least `-1`, so the left tail is eventually zero.
  have hleft : (fun x ↦ P.real {ω | (ξ 0 ω : ℝ) - 1 < -x}) =o[atTop]
      fun x ↦ P.real {ω | x < (ξ 0 ω : ℝ) - 1} :=
    (measureReal_lt_neg_eventuallyEq_zero (c := -1) (.of_forall fun ω ↦ by simp)).trans_isLittleO
      (Asymptotics.isLittleO_zero _ _)
  obtain ⟨α, hα, hstable, t, ht, hcgf, hdens⟩ :=
    hX.exists_cgf_eq_and_charFunDensity_eq_stableDensity_of_isLittleO hXid ha hν hconv' hleft hint
  simp only [hmean, mul_zero, sub_zero] at hcgf hdens
  have hdens0 : ν.charFunDensity 0 = stableDensity α t 0 := congrFun hdens 0
  exact ⟨α, hα, hstable, t, ht, hcgf, hdens0.trans (stableDensity_zero_right hα t),
    hdens0 ▸ stableDensity_zero_pos hα ht⟩

/-- **Attraction to the Cauchy law with norming `n`** forces `P(X 0 > x n) ∼ 1 / (π x n)`. -/
example {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω) / n) atTop id
      (fun _ ↦ P) (cauchyMeasure 0 1)) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ ↦ n * P.real {ω | x * n < X 0 ω}) atTop (𝓝 (1 / (Real.pi * x))) := by
  have hstable : cauchyMeasure 0 1 = stableMeasure 1 0 1 0 := by simp
  have : IsProbabilityMeasure (stableMeasure 1 0 1 0) := hstable ▸ inferInstance
  have hconv' : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - 0) / n) atTop id
      (fun _ ↦ P) (stableMeasure 1 0 1 0) := by
    simpa only [sub_zero, hstable] using hconv
  convert hindep.tendsto_natCast_mul_measureReal_mul_norming_lt hident
    ((eventually_gt_atTop 0).mono fun n hn ↦ Nat.cast_pos.2 hn) one_ne_zero hconv' hx using 2
  simp [stableTailConstant_def, mul_comm]

/-- **A normal limit.** If the limit is a normal law with positive variance `2 s²`, then the
probability that a single summand exceeds `x a n` is `o(1 / n)`. -/
example {X : ℕ → Ω → ℝ} {a b : ℕ → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (ha : ∀ᶠ n in atTop, 0 < a n) {s : ℝ≥0}
    (hs : s ≠ 0) (hconv : TendstoInDistribution
      (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id (fun _ ↦ P)
      (gaussianReal 0 (2 * s ^ 2))) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ ↦ n * P.real {ω | x * a n < X 0 ω}) atTop (𝓝 0) := by
  have hstable : gaussianReal 0 (2 * s ^ 2) = stableMeasure 2 0 s 0 :=
    (stableMeasure_two (by simp) s 0).symm
  have : IsProbabilityMeasure (stableMeasure 2 0 s 0) := hstable ▸ inferInstance
  simp only [hstable] at hconv
  simpa using hindep.tendsto_natCast_mul_measureReal_mul_norming_lt hident ha hs hconv hx

/-- **The scale of the limit has to be positive.** For `X i = 1`, `a n = 1` and `b n = n` the
normalized sums are `0`, so they converge in distribution to `S₀(1, 0, 0, 0)`, the point mass at
`0`, but `n P(X 0 > x a n) → ∞` for `x < 1`. -/
example {x : ℝ} (hx : x < 1) :
    stableMeasure 1 0 0 0 = Measure.dirac 0 ∧
      TendstoInDistribution (fun (n : ℕ) (_ : Ω) ↦ (∑ _i ∈ Finset.range n, (1 : ℝ) - n) / 1) atTop
        id (fun _ ↦ P) (Measure.dirac 0) ∧
      Tendsto (fun n : ℕ ↦ n * P.real {_ω : Ω | x * 1 < (1 : ℝ)}) atTop atTop := by
  refine ⟨by simp, ?_, ?_⟩
  · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, sub_self, zero_div]
    exact tendstoInDistribution_of_identDistrib 0 (fun _ ↦ .refl aemeasurable_const)
      ⟨aemeasurable_const, aemeasurable_id, by simp⟩
  · simpa [hx] using tendsto_natCast_atTop_atTop

end TauCeti.Examples.DomainOfAttractionTails
