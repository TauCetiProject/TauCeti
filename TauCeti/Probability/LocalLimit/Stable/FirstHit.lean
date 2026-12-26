/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Analysis.Bochner.CharFun.Inversion
public import TauCeti.MeasureTheory.Measure.Dirac
public import TauCeti.Probability.LocalLimit.MaximalSpan.Basic
import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Norming
import TauCeti.Probability.LocalLimit.FirstHit
import TauCeti.Probability.LocalLimit.Stable.Lattice

/-!
# First passage of left-continuous walks in a stable domain of attraction

Let `Y 0, Y 1, …` be independent identically distributed integer random variables with `Y 0 ≥ -1`
almost surely, whose law has maximal span `d` on `c + dℤ`, and let `Sₙ = Y 0 + ⋯ + Y (n - 1)`.
Suppose that `(Sₙ - b n) / a n` converges in distribution to a law `ν` that is not a point mass,
where `a n > 0` for large `n`, and let `g = Measure.charFunDensity ν` be the continuous density of
`ν`. Let `τₖ` be the first time at which the walk `k + Sₙ` is at `0`. Then for every `ε > 0`, for
all large `n` and all `k` with `d ∣ k + n c`,

`|(a n / d) · n · P(τₖ = n) - k · g((-k - b n) / a n)| ≤ ε k`.

The law `ν` is a stable law of some index `0 < α ≤ 2`, but this is a consequence and not a
hypothesis. The norming constants `a n` and the centering constants `b n` are arbitrary. Finite
variance, where `a n = √n` and `g` is a normal density, is
`ProbabilityTheory.iIndepFun.localLimit_firstHit_gaussianPDFReal`.

As there, `{τₖ = n}` is written out as the event that `k + S_s > 0` for all `s < n` and
`k + Sₙ = 0`.

## Main results

In the namespace `ProbabilityTheory`:

* `iIndepFun.localLimit_firstHit_of_tendstoInDistribution`: the estimate above.
* `iIndepFun.eventually_abs_mul_measureReal_firstHit_sub_le_of_tendstoInDistribution`:
  `n · P(τₖ = n) - d (k / a n) g((-k - b n) / a n) → 0`, uniformly over the starting points
  `k ≤ A · a n` with `d ∣ k + n c`.
* `iIndepFun.tendsto_mul_measureReal_firstHit_of_tendstoInDistribution`: for a fixed starting point
  `k`, if `b n / a n → y`, then `n · a n · P(τₖ = n) → d k g(-y)` along the `n` with
  `d ∣ k + n c`.

## References

* I. Kortchemski, *A simple proof of Duquesne's theorem on contour processes of conditioned
  Galton–Watson trees*, Séminaire de Probabilités XLV (2013), for centred steps of span one in the
  domain of attraction of a stable law of index in `(1, 2]`: Lemma 3 (i), p. 550, and its proof in
  §3.3, p. 555, and Lemma 1 (i), p. 544, for the fixed starting point `k = 1`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset TauCeti
open scoped Topology

namespace ProbabilityTheory.iIndepFun

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℤ}
  {c : ℤ} {d : ℕ} {a b : ℕ → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- **The local limit theorem for first passage times in a stable domain of attraction.** Let `Y i`
be independent identically distributed integer random variables with `Y 0 ≥ -1` almost surely, whose
law has maximal span `d` on `c + dℤ`, and let `a n > 0` for large `n`. Suppose that
`(Y 0 + ⋯ + Y (n - 1) - b n) / a n` converges in distribution to a law `ν` that is not a point mass,
and let `g` be the continuous density `Measure.charFunDensity ν` of the stable law `ν`. Let `τₖ` be
the first time at which the walk `k + Y 0 + ⋯` is at `0`. Then for every `ε > 0`, for all large `n`
and all `k : ℕ` with `d ∣ k + n c`,
`|(a n / d) · n · P(τₖ = n) - k · g((-k - b n) / a n)| ≤ ε k`. -/
theorem localLimit_firstHit_of_tendstoInDistribution (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hstep : ∀ᵐ ω ∂P, -1 ≤ Y 0 ω)
    (hspan : (P.map (Y 0)).HasMaximalSpan c d) (ha : ∀ᶠ n in atTop, 0 < a n)
    (hν : ¬ IsDegenerate ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ range n, (Y i ω : ℝ) - b n) / a n)
      atTop id (fun _ ↦ P) ν) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (d : ℤ) ∣ k + n * c →
      |a n / d * n * P.real {ω | (∀ s < n, 0 < (k : ℤ) + ∑ i ∈ range s, Y i ω) ∧
          (k : ℤ) + ∑ i ∈ range n, Y i ω = 0} -
        k * ν.charFunDensity ((-k - b n) / a n)| ≤ ε * k :=
  hindep.localLimit_firstHit_of_localLimit hident hstep
    (hindep.localLimit_stable_lattice hident hspan ha hν hconv)

/-- **First passage from starting points of the order of the norming constants, in a stable domain
of attraction.** Under the hypotheses of `localLimit_firstHit_of_tendstoInDistribution`,
`n · P(τₖ = n) - d (k / a n) g((-k - b n) / a n) → 0` uniformly over the `k ≤ A · a n` with
`d ∣ k + n c`, for every real `A`. -/
theorem eventually_abs_mul_measureReal_firstHit_sub_le_of_tendstoInDistribution
    (hindep : iIndepFun Y P) (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (hstep : ∀ᵐ ω ∂P, -1 ≤ Y 0 ω) (hspan : (P.map (Y 0)).HasMaximalSpan c d)
    (ha : ∀ᶠ n in atTop, 0 < a n) (hν : ¬ IsDegenerate ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ range n, (Y i ω : ℝ) - b n) / a n)
      atTop id (fun _ ↦ P) ν) (A : ℝ) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (d : ℤ) ∣ k + n * c → k ≤ A * a n →
      |n * P.real {ω | (∀ s < n, 0 < (k : ℤ) + ∑ i ∈ range s, Y i ω) ∧
          (k : ℤ) + ∑ i ∈ range n, Y i ω = 0} -
        d * (k / a n) * ν.charFunDensity ((-k - b n) / a n)| ≤ ε :=
  hindep.eventually_abs_mul_measureReal_firstHit_sub_le_of_localLimit hident hstep hspan.pos.ne'
    (hindep.localLimit_stable_lattice hident hspan ha hν hconv) A

/-- **First passage from a fixed starting point, in a stable domain of attraction.** Under the
hypotheses of `localLimit_firstHit_of_tendstoInDistribution`, if `b n / a n → y`, then
`n · a n · P(τₖ = n) → d k g(-y)` along the `n` with `d ∣ k + n c`. For walks normalized without
centering, `y = 0`. The limit is `0` if `-y` is outside the support of `ν`. The statement is vacuous
if no `n` satisfies `d ∣ k + n c`. -/
theorem tendsto_mul_measureReal_firstHit_of_tendstoInDistribution (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hstep : ∀ᵐ ω ∂P, -1 ≤ Y 0 ω)
    (hspan : (P.map (Y 0)).HasMaximalSpan c d) (ha : ∀ᶠ n in atTop, 0 < a n)
    (hν : ¬ IsDegenerate ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ range n, (Y i ω : ℝ) - b n) / a n)
      atTop id (fun _ ↦ P) ν) {y : ℝ} (hb : Tendsto (fun n ↦ b n / a n) atTop (𝓝 y)) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ n * a n * P.real {ω | (∀ s < n, 0 < (k : ℤ) + ∑ i ∈ range s, Y i ω) ∧
        (k : ℤ) + ∑ i ∈ range n, Y i ω = 0})
      (atTop ⊓ 𝓟 {n | (d : ℤ) ∣ k + n * c}) (𝓝 (d * k * ν.charFunDensity (-y))) := by
  have hcast : Measurable (Int.cast : ℤ → ℝ) := measurable_of_countable _
  exact hindep.tendsto_mul_measureReal_firstHit_of_localLimit hident hstep
    ((hindep.comp _ fun _ ↦ hcast).tendsto_norming_atTop (fun i ↦ (hident i).comp hcast) ha hν
      hconv) hb Measure.continuous_charFunDensity.continuousAt
    (hindep.localLimit_stable_lattice hident hspan ha hν hconv) k

end ProbabilityTheory.iIndepFun
