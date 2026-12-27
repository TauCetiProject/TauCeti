/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.LocalLimit.Subcritical
import TauCeti.Probability.Distributions.Stable.Classification
import TauCeti.Probability.Distributions.Stable.NormalAttraction
import TauCeti.Probability.GaltonWatson.PoissonExtinction
import TauCeti.Probability.Independence.IdenticallyDistributed

/-!
# Examples: the total progeny of many subcritical individuals

Worked cases of the local limit theorems for the total number of vertices `|F_r|` of `r` independent
subcritical Bienaymé–Galton–Watson trees, as `r → ∞`.

* Poisson offspring of mean `c < 1`, of variance `c` and span `1` for `c ≠ 0`: the total progeny `T`
  of the Galton–Watson process started from `r` individuals satisfies
  `√r · P(T = n) - h((n - r / (1 - c)) / √r) → 0`, uniformly in `n`, where `h` is the density of
  `N(0, c / (1 - c) ^ 3)`.
* Offspring laws whose characteristic function, once centred, has the first-order behaviour at `0`
  of that of a centred stable law of index `α > 1`: the scale is `r ^ (1 / α)`.
-/

public section

open Asymptotics Filter MeasureTheory Measure ProbabilityTheory TauCeti TauCeti.Probability
open scoped NNReal Topology

namespace TauCeti.Examples.GaltonWatsonLocalLimitSubcritical

/-- For Poisson offspring of mean `c` with `0 < c < 1`, the total progeny `T` of the Galton–Watson
process started from `r` individuals satisfies `√r · P_r(T = n) - h((n - r / (1 - c)) / √r) → 0` as
`r → ∞`, uniformly in `n`, where `h` is the density of `N(0, c / (1 - c) ^ 3)`. -/
example {c : ℝ≥0} (hc0 : c ≠ 0) (hc : c < 1) : ∀ ε > 0, ∀ᶠ r : ℕ in atTop, ∀ n : ℕ,
    |√(r : ℝ) * (markovChainLaw (dirac r) (poissonMeasure c).gwKernel).real
        {x | totalProgeny x = n} -
      gaussianPDFReal 0 (c / (1 - c) ^ 3 : ℝ).toNNReal ((n - r / (1 - c)) / √(r : ℝ))| ≤ ε := by
  have hspan : (poissonMeasure c).offspringSpan = 1 :=
    Nat.dvd_one.1 (offspringSpan_dvd (by simp [poissonMeasure_singleton, Real.exp_pos, hc0,
      pos_iff_ne_zero]))
  have h := localLimit_bgwForestLaw_sum_vertexCount_atTop_of_offspringMean_lt_one (poissonMeasure c)
    (by rw [offspringMean_poissonMeasure]; exact_mod_cast hc)
  simpa [hspan, Nat.modEq_one, measureReal_def,
    markovChainLaw_gwKernel_totalProgeny_eq_bgwForestLaw] using h

/-- Let `ν` be an offspring law of span `d`, let `m < 1`, and suppose that the characteristic
function of `ξ - m`, for `ξ` of law `ν`, agrees at `0`, up to `o(|t| ^ α)`, with that of a stable
law of index `α > 1`, positive scale and mean `0`. Then, with `f` the density of the stable law and
`κ = (1 - m) ^ (1 + 1 / α)`, as `r → ∞`,
`(r ^ (1 / α) / d) · P(|F_r| = n) - κ f(κ (n - r / (1 - m)) / r ^ (1 / α)) → 0`, uniformly over the
`n ≡ r (mod d)`. -/
example {α β l m : ℝ} {s : ℝ≥0} (hα : 1 < α) (hs : 0 < s) (hl : stableS1Location α β s l = 0)
    (hm : m < 1) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hφ : (fun t ↦ charFun (ν.map fun k : ℕ ↦ (k : ℝ) - m) t - charFun (stableMeasure α β s l) t)
      =o[𝓝 0] fun t ↦ |t| ^ α) :
    ∀ ε > 0, ∀ᶠ r : ℕ in atTop, ∀ n : ℕ, n ≡ r [MOD ν.offspringSpan] →
      |(r : ℝ) ^ α⁻¹ / ν.offspringSpan *
          (bgwForestLaw ν r).real {F | ∑ i, (F i).vertexCount = n} -
        (1 - m) ^ (1 + α⁻¹) * stablePDFReal α β s l
          ((1 - m) ^ (1 + α⁻¹) * ((n - r / (1 - m)) / (r : ℝ) ^ α⁻¹))| ≤ ε := by
  have hiid := ν.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)
  have hsub := hiid.comp (f := fun k : ℕ ↦ (k : ℝ) - m) .of_discrete
  have := (hsub.hasLaw 0).isProbabilityMeasure_iff.1 inferInstance
  obtain ⟨hα', hβ⟩ := mem_Ioc_and_abs_le_one_of_isLittleO_sub_charFun_stableMeasure (by simp) hφ
  have := isProbabilityMeasure_stableMeasure hα' hβ s l
  have hconv := hsub.iIndepFun.tendstoInDistribution_of_isLittleO_sub_charFun_stableMeasure
    (hsub.identDistrib · 0) (by rwa [hsub.map_eq])
  simpa only [stablePDFReal_def] using
    hiid.iIndepFun.localLimit_bgwForestLaw_sum_vertexCount_atTop_of_tendstoInDistribution
      hiid.hasLaw ((eventually_gt_atTop 0).mono fun n hn ↦ by positivity)
      (isStableLawWithIndex_stableMeasure hα' hβ hs l) hα hm
      (by simpa [stableCentering_of_ne_one hα.ne', hl] using hconv)

end TauCeti.Examples.GaltonWatsonLocalLimitSubcritical
