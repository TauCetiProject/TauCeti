/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Stable.PDF
public import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Centering
public import TauCeti.Probability.LocalLimit.Stable.Lattice
public import TauCeti.Probability.LocalLimit.Stable.Nonlattice
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Distributions.Stable.Classification
import TauCeti.Probability.Distributions.Stable.Sum

/-!
# No centering below index one: examples

Let `S n` be the sums of independent identically distributed summands for which `(S n - b n) / a n`
converges in distribution to a stable law `S₀(α, β, s, m)` with `α < 1` and `s > 0`, where `a n > 0`
for all large `n`. By `ProbabilityTheory.iIndepFun.tendstoInDistribution_sum_range_div_of_lt_one`,
`S n / a n` converges in distribution to `S₀(α, β, s, β s tan(π α / 2))`. The examples are the
following.

* The lattice and the nonlattice local limit theorems hold for `S n / a n`, without centering.
* For independent summands with law `S₀(1, 1, 1, 0)`, of index `α = 1`, we can take `a n = n` and
  `b n = (2 / π) n log n`, and `b n / a n` tends to infinity.
* For the constant summands `1`, `a n = 1` and `b n = n`, the limit is a point mass and `b n / a n`
  tends to infinity.
-/

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal Topology

namespace TauCeti.Examples.Centering

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {a b : ℕ → ℝ} {α β m : ℝ} {s : ℝ≥0}

/-- **The lattice local limit theorem without centering.** For integer summands whose law has
maximal span `d` on `c + dℤ`, `a n / d · P(S n = k) - g(k / a n) → 0` uniformly over the integers
`k` in `n c + dℤ`, where `g` is the density of the stable law with `S₁` location `0`. -/
example {X : ℕ → Ω → ℤ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {c : ℤ} {d : ℕ} (hspan : (P.map (X 0)).HasMaximalSpan c d) (ha : ∀ᶠ n in atTop, 0 < a n)
    (hα : α < 1) (hs : s ≠ 0) [IsProbabilityMeasure (stableMeasure α β s m)]
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, (X i ω : ℝ) - b n) / a n)
      atTop id (fun _ ↦ P) (stableMeasure α β s m)) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℤ, (d : ℤ) ∣ k - n * c →
      |a n / d * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} -
        stablePDFReal α β s (β * s * Real.tan (Real.pi * α / 2)) (k / a n)| ≤ ε := by
  obtain ⟨hα', hβ⟩ := isProbabilityMeasure_stableMeasure_iff.1
    ‹IsProbabilityMeasure (stableMeasure α β s m)›
  have := isProbabilityMeasure_stableMeasure hα' hβ s (β * s * Real.tan (Real.pi * α / 2))
  have hcast : Measurable (Int.cast : ℤ → ℝ) := measurable_of_countable _
  have h := (hindep.comp _ fun _ ↦ hcast).tendstoInDistribution_sum_range_div_of_lt_one
    (fun i ↦ (hident i).comp hcast) ha hα hs hconv
  simpa [stablePDFReal_def] using hindep.localLimit_stable_lattice (b := 0) hident hspan ha
    (not_isDegenerate_stableMeasure (pos_iff_ne_zero.2 hs) _) (by simpa using h)

/-- **Stone's local limit theorem without centering.** For summands with a nonlattice law,
`a n · P(S n ∈ [x, x + h]) - h g(x / a n) → 0` uniformly in `x` and in `h ∈ [0, H]`, where `g` is
the density of the stable law with `S₁` location `0`. -/
example {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hlattice : ¬ (P.map (X 0)).IsLatticeLaw) (ha : ∀ᶠ n in atTop, 0 < a n)
    (hα : α < 1) (hs : s ≠ 0) [IsProbabilityMeasure (stableMeasure α β s m)]
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n)
      atTop id (fun _ ↦ P) (stableMeasure α β s m)) (H : ℝ) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, ∀ h ∈ Icc 0 H,
      |a n * P.real {ω | ∑ i ∈ Finset.range n, X i ω ∈ Icc x (x + h)} -
        h * stablePDFReal α β s (β * s * Real.tan (Real.pi * α / 2)) (x / a n)| ≤ ε := by
  obtain ⟨hα', hβ⟩ := isProbabilityMeasure_stableMeasure_iff.1
    ‹IsProbabilityMeasure (stableMeasure α β s m)›
  have := isProbabilityMeasure_stableMeasure hα' hβ s (β * s * Real.tan (Real.pi * α / 2))
  have h := hindep.tendstoInDistribution_sum_range_div_of_lt_one hident ha hα hs hconv
  simpa [stablePDFReal_def] using hindep.localLimit_stable_nonlattice (b := 0) hident hlattice ha
    (not_isDegenerate_stableMeasure (pos_iff_ne_zero.2 hs) _) (by simpa using h) H

/-- **Index one needs centering.** For independent summands with law `S₀(1, 1, 1, 0)`, the sums
`(S n - (2 / π) n log n) / n` converge in distribution to `S₀(1, 1, 1, 0)`, and the ratio of the
centering and norming constants tends to infinity. -/
example {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (stableMeasure 1 1 1 0) P) :
    haveI := isProbabilityMeasure_stableMeasure (α := 1) (β := 1) (by norm_num) (by norm_num) 1 0
    TendstoInDistribution (fun (n : ℕ) ω ↦
      (∑ i ∈ Finset.range n, X i ω - 2 / Real.pi * (n * Real.log n)) / n) atTop id (fun _ ↦ P)
      (stableMeasure 1 1 1 0) ∧
    Tendsto (fun n : ℕ ↦ 2 / Real.pi * (n * Real.log n) / n) atTop atTop := by
  have := isProbabilityMeasure_stableMeasure (α := 1) (β := 1) (by norm_num) (by norm_num) 1 0
  constructor
  · refine (tendstoInDistribution_const (l := atTop) (ι := ℕ)
      (μ' := stableMeasure 1 1 1 0) aemeasurable_id).congr_map (fun n ↦ ?_) aemeasurable_id ?_ rfl
    · have := fun i ↦ (hlaw i).aemeasurable
      fun_prop
    · filter_upwards [eventually_gt_atTop 0] with n hn
      simpa [stableCentering_one] using (hindep.hasLaw_finset_sum_sub_div_stableMeasure hlaw
        (Finset.nonempty_range_iff.2 hn.ne')).map_eq.symm
  · refine ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by positivity : 0 < 2 / Real.pi)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Function.comp_apply]
    field_simp

/-- **A point mass as the limit.** The assumption that the scale is nonzero is needed: for the
constant summands `1`, `a n = 1` and `b n = n`, the limit law is the point mass at `0`, which is
`S₀(1 / 2, 0, 0, 0)`, and `b n / a n = n` does not converge. -/
example :
    haveI := isProbabilityMeasure_stableMeasure (α := 2⁻¹) (β := 0) (by norm_num) (by norm_num) 0 0
    TendstoInDistribution (fun (n : ℕ) (_ : Ω) ↦ (∑ _i ∈ Finset.range n, (1 : ℝ) - n) / 1) atTop id
      (fun _ ↦ P) (stableMeasure 2⁻¹ 0 0 0) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ) / 1) atTop atTop := by
  have := isProbabilityMeasure_stableMeasure (α := 2⁻¹) (β := 0) (by norm_num) (by norm_num) 0 0
  refine ⟨?_, by simpa using tendsto_natCast_atTop_atTop⟩
  refine (tendstoInDistribution_const (l := atTop) (ι := ℕ)
    (μ' := stableMeasure 2⁻¹ 0 0 0) aemeasurable_id).congr_map (fun n ↦ by fun_prop)
    aemeasurable_id (.of_forall fun n ↦ ?_) rfl
  simp [stableMeasure_zero_scale (α := 2⁻¹) (β := 0) (by norm_num) (by norm_num)]

end TauCeti.Examples.Centering
