/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Bochner.CharFun.Inversion
public import TauCeti.Probability.InfinitelyDivisible.Stable
public import TauCeti.Probability.LocalLimit.MaximalSpan.Basic
import TauCeti.Analysis.Asymptotics.RegularVariation.Sequence
import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Norming
import TauCeti.Probability.LocalLimit.NegativeDrift
import TauCeti.Probability.LocalLimit.Stable.Lattice

/-!
# First passage of walks with negative drift in a stable domain, from high starting points

Let `Y 0, Y 1, …` be independent identically distributed integer random variables with `Y 0 ≥ -1`
almost surely, whose law has maximal span `d` on `c + dℤ`, and let `Sₙ = Y 0 + ⋯ + Y (n - 1)`. Let
`τₖ` be the first time at which the walk `k + Sₙ`, started at `k ∈ ℕ`, is at `0`.

Suppose that `(Sₙ + n v) / a n` converges in distribution to a stable law of index `α > 1`, with
density `g`, where `v > 0` and `a n > 0` for large `n`. Then, uniformly over the `n` with
`d ∣ k + n c`,

`(a k / d) · P(τₖ = n) - v ^ (1 + 1 / α) g(v ^ (1 + 1 / α) (n - k / v) / a k) → 0` as `k → ∞`.

So `(τₖ - k / v) / a k` is locally close to `v ^ (-1 - 1 / α) Z`, where `Z` has the stable law.

As in `TauCeti.Probability.LocalLimit.NegativeDrift`, `{τₖ = n}` is written out as the event that
`k + S_s > 0` for all `s < n` and `k + Sₙ = 0`.

## Proof

The norming `a` is regularly varying of index `1 / α < 1`, so `a n = o(n)`, and Gnedenko's local
limit theorem for `Sₙ` can be transferred to `τₖ` by
`ProbabilityTheory.iIndepFun.localLimit_firstHit_atTop_of_localLimit`.

## Main results

* `ProbabilityTheory.iIndepFun.localLimit_firstHit_atTop_of_tendstoInDistribution`: the estimate
  above.

## References

* I. Kortchemski, *A simple proof of Duquesne's theorem on contour processes of conditioned
  Galton–Watson trees*, Séminaire de Probabilités XLV (2013), Lemma 3 (i), p. 550, and its proof in
  §3.3, p. 555, for the estimate as `n → ∞`, for centred steps.
* I. A. Ibragimov and Yu. V. Linnik, *Independent and Stationary Sequences of Random Variables*,
  Wolters–Noordhoff, 1971, Theorem 4.2.1, p. 121, for the general local limit theorem in a stable
  domain of attraction, which applies to `τₖ` as a sum of `k` independent copies of `τ₁`.
-/

public section

open Asymptotics Filter Finset MeasureTheory TauCeti
open scoped Topology

namespace ProbabilityTheory.iIndepFun

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℕ → Ω → ℤ} {c : ℤ} {d : ℕ}

/-- **First passage times of a walk with negative drift in a stable domain of attraction, from high
starting points.** Let `Y i` be independent identically distributed integer random variables with
`Y 0 ≥ -1` almost surely, whose law has maximal span `d` on `c + dℤ`, and let `a n > 0` for large
`n`. Suppose that `(Y 0 + ⋯ + Y (n - 1) + n v) / a n` converges in distribution to a stable law `ν`
of index `α > 1`, where `v > 0`, and let `g` be the continuous density `Measure.charFunDensity ν` of
`ν`. Let `τₖ` be the first time at which the walk `k + Y 0 + ⋯` is at `0`. Then, as `k → ∞`,
uniformly over the `n` with `d ∣ k + n c`,
`(a k / d) · P(τₖ = n) - v ^ (1 + 1 / α) g(v ^ (1 + 1 / α) (n - k / v) / a k) → 0`. -/
theorem localLimit_firstHit_atTop_of_tendstoInDistribution [IsProbabilityMeasure P]
    (hindep : iIndepFun Y P) (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (hstep : ∀ᵐ ω ∂P, -1 ≤ Y 0 ω) (hspan : (P.map (Y 0)).HasMaximalSpan c d) {a : ℕ → ℝ}
    (ha : ∀ᶠ n in atTop, 0 < a n) {ν : Measure ℝ} [IsProbabilityMeasure ν] {α v : ℝ}
    (hν : IsStableLawWithIndex α ν) (hα : 1 < α) (hv : 0 < v)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ range n, (Y i ω : ℝ) + n * v) / a n)
      atTop id (fun _ ↦ P) ν) :
    ∀ ε > 0, ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, (d : ℤ) ∣ k + n * c →
      |a k / d * P.real {ω | (∀ s < n, 0 < (k : ℤ) + ∑ i ∈ range s, Y i ω) ∧
          (k : ℤ) + ∑ i ∈ range n, Y i ω = 0} -
        v ^ (1 + α⁻¹) * ν.charFunDensity (v ^ (1 + α⁻¹) * ((n - k / v) / a k))| ≤ ε := by
  have hcast : Measurable (Int.cast : ℤ → ℝ) := measurable_of_countable _
  have hconv' : TendstoInDistribution
      (fun n ω ↦ (∑ i ∈ range n, (Y i ω : ℝ) - -(n * v)) / a n) atTop id (fun _ ↦ P) ν := by
    simpa only [sub_neg_eq_add] using hconv
  have hrv := (hindep.comp _ fun _ ↦ hcast).isRegularlyVarying_norming
    (fun i ↦ (hident i).comp hcast) ha hν hconv'
  refine hindep.localLimit_firstHit_atTop_of_localLimit hident hstep hrv
    (by linarith [inv_pos.2 hν.index_pos])
    (by simpa using hrv.isLittleO_rpow_of_natCeil (σ := 1) (inv_lt_one_of_one_lt₀ hα)) hv
    Measure.continuous_charFunDensity Measure.tendsto_charFunDensity_cocompact ?_
  simpa only [sub_neg_eq_add] using
    hindep.localLimit_stable_lattice hident hspan ha hν.not_isDegenerate hconv'

end ProbabilityTheory.iIndepFun
