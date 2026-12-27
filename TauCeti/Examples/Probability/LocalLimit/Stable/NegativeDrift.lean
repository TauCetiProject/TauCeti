/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LocalLimit.Stable.NegativeDrift
import TauCeti.Probability.Distributions.Stable.Classification
import TauCeti.Probability.Distributions.Stable.NormalAttraction

/-!
# Example: first passage of walks with negative drift and heavy tails

Let `τₖ` be the first time at which a walk started at `k`, with independent identically distributed
integer steps that are at least `-1` and have mean `-v < 0`, is at `0`. If the characteristic
function of the steps plus `v` has the first-order behaviour at `0` of that of a centred stable law
of index `α > 1`, the fluctuations of `τₖ` around `k / v` are at the scale `k ^ (1 / α)`.
-/

public section

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped NNReal Topology

namespace TauCeti.Examples.LocalLimitStableNegativeDrift

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ℤ}

/-- Let the steps be independent identically distributed integer random variables that are at least
`-1`, whose law has maximal span `d` on `c + dℤ`. Let `v > 0`, and let the characteristic function
of the steps plus `v` agree at `0`, up to `o(|t| ^ α)`, with that of a stable law of index `α > 1`,
positive scale and mean `0`. Then, with `f` the density of the stable law and
`κ = v ^ (1 + 1 / α)`, as `k → ∞`,
`(k ^ (1 / α) / d) · P(τₖ = n) - κ f(κ (n - k / v) / k ^ (1 / α)) → 0`, uniformly over the `n` with
`d ∣ k + n c`. -/
example {α β m v : ℝ} {s : ℝ≥0} (hα : 1 < α) (hs : 0 < s) (hm : stableS1Location α β s m = 0)
    (hv : 0 < v) (hindep : iIndepFun ξ P) (hident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    (hstep : ∀ᵐ ω ∂P, -1 ≤ ξ 0 ω) {c : ℤ} {d : ℕ} (hspan : (P.map (ξ 0)).HasMaximalSpan c d)
    (hφ : (fun t ↦ charFun (P.map fun ω ↦ (ξ 0 ω : ℝ) + v) t - charFun (stableMeasure α β s m) t)
      =o[𝓝 0] fun t ↦ |t| ^ α) :
    ∀ ε > 0, ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, (d : ℤ) ∣ k + n * c →
      |(k : ℝ) ^ α⁻¹ / d * P.real {ω | (∀ s < n, 0 < (k : ℤ) + ∑ i ∈ range s, ξ i ω) ∧
          (k : ℤ) + ∑ i ∈ range n, ξ i ω = 0} -
        v ^ (1 + α⁻¹) *
          stablePDFReal α β s m (v ^ (1 + α⁻¹) * ((n - k / v) / (k : ℝ) ^ α⁻¹))| ≤ ε := by
  have := hindep.isProbabilityMeasure
  have hadd : Measurable fun x : ℤ ↦ (x : ℝ) + v := measurable_of_countable _
  have := (Measure.isProbabilityMeasure_map_iff
    (hadd.comp_aemeasurable (hident 0).aemeasurable_fst)).2 inferInstance
  obtain ⟨hα', hβ⟩ := mem_Ioc_and_abs_le_one_of_isLittleO_sub_charFun_stableMeasure (by simp) hφ
  have := isProbabilityMeasure_stableMeasure hα' hβ s m
  have hconv := (hindep.comp _ fun _ ↦
    hadd).tendstoInDistribution_of_isLittleO_sub_charFun_stableMeasure
      (fun i ↦ (hident i).comp hadd) hφ
  simpa only [stablePDFReal_def] using
    hindep.localLimit_firstHit_atTop_of_tendstoInDistribution hident hstep hspan
      ((eventually_gt_atTop 0).mono fun n hn ↦ by positivity)
      (isStableLawWithIndex_stableMeasure hα' hβ hs m) hα hv
      (by simpa [stableCentering_of_ne_one hα.ne', hm, sum_add_distrib] using hconv)

end TauCeti.Examples.LocalLimitStableNegativeDrift
