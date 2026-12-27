/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LocalLimit.Stable.FirstHit
public import TauCeti.Probability.RandomWalk.Simple
import Mathlib.Probability.CentralLimitTheorem
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.CharFun
import TauCeti.Probability.Distributions.Stable.Classification
import TauCeti.Probability.Distributions.Stable.NormalAttraction

/-!
# Examples: first passage of left-continuous walks from a fixed starting point

Let `Sₙ` be the position at time `n` of a walk with independent identically distributed steps which
are at least `-1`, and let `τₖ` be the first time at which the walk started at `k` is at `0`.

* For the simple random walk, whose steps have maximal span `2` on `1 + 2ℤ`, `Sₙ / √n` converges in
  distribution to `N(0, 1)`, and `n √n P(τₖ = n) → 2 k / √(2π)` along the `n` with the parity of
  `k`.
* If the characteristic function of the steps has the first-order behaviour at `0` of that of a
  stable law of index `α ≠ 1` and `S₁` location `0`, with density `f`, then
  `n ^ (1 + 1 / α) P(τₖ = n) → d k f(0)`, where `d` is the maximal span of the steps.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Filter Finset Asymptotics
open scoped NNReal Topology

namespace TauCeti.Examples.LocalLimitStableFirstHit

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ℤ}

/-- For the simple random walk, with the norming `√n` and the limit law `N(0, 1)`,
`n √n P(τₖ = n) → 2 k / √(2π)` along the `n` with `k + n` even. -/
theorem tendsto_mul_measureReal_firstHit (h : IsSimpleRandomWalk P ξ) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ n * √(n : ℝ) *
        P.real {ω | (∀ s < n, 0 < (k : ℤ) + ∑ i ∈ range s, ξ i ω) ∧
          (k : ℤ) + ∑ i ∈ range n, ξ i ω = 0})
      (atTop ⊓ 𝓟 {n | 2 ∣ (k : ℤ) + n}) (𝓝 (2 * k / √(2 * Real.pi))) := by
  have := h.indep.isProbabilityMeasure
  have hcast : Measurable (Int.cast : ℤ → ℝ) := measurable_of_countable _
  have hspan : (P.map (ξ 0)).HasMaximalSpan 1 2 := (h.hasLaw 0).map_eq ▸ hasMaximalSpan_signLaw
  have hlaw := (h.hasLaw 0).intCast_of_signLaw
  have hmean := hlaw.integral_rademacherMeasure
  have hvar := hlaw.variance_rademacherMeasure
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub (X := fun i ω ↦ (ξ i ω : ℝ)) HasLaw.id
    (memLp_two_of_variance_ne_zero hlaw.aemeasurable.aestronglyMeasurable (by simp [hvar]))
    (h.indep.comp _ fun _ ↦ hcast) fun i ↦ (h.identDistrib i 0).comp hcast
  simp only [hmean, hvar, Real.toNNReal_one, mul_zero, ← div_eq_inv_mul] at hclt
  have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  have hlim := h.indep.tendsto_mul_measureReal_firstHit_of_tendstoInDistribution
    (h.identDistrib · 0) (h.ae_neg_one_le 0) hspan (b := 0)
    ((eventually_gt_atTop 0).mono fun n hn ↦ by positivity)
    (Measure.not_isDegenerate_of_nullSingletonClass _) hclt (y := 0) (by simp) k
  simpa [charFunDensity_gaussianReal, gaussianPDFReal_self, div_eq_mul_inv] using hlim

/-- Let the characteristic function of the steps agree at `0`, up to `o(|t| ^ α)`, with that of a
stable law of index `α ≠ 1`, positive scale and `S₁` location `0`, such as a centred stable law of
index `α ∈ (1, 2]`. Then no centering is needed, and with `f` the density of the stable law,
`n ^ (1 + 1 / α) P(τₖ = n) → d k f(0)` along the `n` with `d ∣ k + n c`. -/
example {α β m : ℝ} {s : ℝ≥0} (hα : α ≠ 1) (hs : 0 < s) (hm : stableS1Location α β s m = 0)
    (hindep : iIndepFun ξ P) (hident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    (hstep : ∀ᵐ ω ∂P, -1 ≤ ξ 0 ω) {c : ℤ} {d : ℕ} (hspan : (P.map (ξ 0)).HasMaximalSpan c d)
    (hφ : (fun t ↦ charFun (P.map fun ω ↦ (ξ 0 ω : ℝ)) t - charFun (stableMeasure α β s m) t)
      =o[𝓝 0] fun t ↦ |t| ^ α) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ n * (n : ℝ) ^ α⁻¹ *
        P.real {ω | (∀ s < n, 0 < (k : ℤ) + ∑ i ∈ range s, ξ i ω) ∧
          (k : ℤ) + ∑ i ∈ range n, ξ i ω = 0})
      (atTop ⊓ 𝓟 {n | (d : ℤ) ∣ k + n * c}) (𝓝 (d * k * stablePDFReal α β s m 0)) := by
  have := hindep.isProbabilityMeasure
  have hcast : Measurable (Int.cast : ℤ → ℝ) := measurable_of_countable _
  have := (Measure.isProbabilityMeasure_map_iff
    (hcast.comp_aemeasurable (hident 0).aemeasurable_fst)).2 inferInstance
  obtain ⟨hα', hβ⟩ := mem_Ioc_and_abs_le_one_of_isLittleO_sub_charFun_stableMeasure (by simp) hφ
  have := isProbabilityMeasure_stableMeasure hα' hβ s m
  have hconv := (hindep.comp _ fun _ ↦
    hcast).tendstoInDistribution_of_isLittleO_sub_charFun_stableMeasure
      (fun i ↦ (hident i).comp hcast) hφ
  have hlim := hindep.tendsto_mul_measureReal_firstHit_of_tendstoInDistribution hident hstep hspan
    ((eventually_gt_atTop 0).mono fun n hn ↦ by positivity)
    (isStableLawWithIndex_stableMeasure hα' hβ hs m).not_isDegenerate hconv (y := 0)
    (by simp [stableCentering_of_ne_one hα, hm]) k
  rwa [neg_zero, ← stablePDFReal_def] at hlim

end TauCeti.Examples.LocalLimitStableFirstHit
