/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.RegularVariation.TruncatedMoment
public import TauCeti.Analysis.Bochner.CharFun.Inversion
public import TauCeti.Probability.InfinitelyDivisible.Stable
public import TauCeti.Probability.LocalLimit.MaximalSpan.Basic
import TauCeti.Probability.Distributions.Gaussian.Smooth
import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Norming
import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Uncentered
import TauCeti.Probability.LocalLimit.FirstHit
import TauCeti.Probability.LocalLimit.Stable.Lattice
import TauCeti.Probability.LocalLimit.Stable.SlowVariation
import TauCeti.Probability.Moments.Tail.Basic

/-!
# First passage of left-continuous walks in a stable domain of attraction

Let `Y 0, Y 1, …` be independent identically distributed integer random variables with `Y 0 ≥ -1`
almost surely, whose law has maximal span `d` on `c + dℤ`, and let `Sₙ = Y 0 + ⋯ + Y (n - 1)`.
Let `τₖ` be the first time at which the walk `k + Sₙ` is at `0`. This file gives the local limit
theorem for `τₖ` when the law of `Y 0` is in the domain of attraction of a stable law.

As in the case of the scale `√n`, `{τₖ = n}` is written out as the event that `k + S_s > 0` for all
`s < n` and `k + Sₙ = 0`.

## Convergence in distribution to an arbitrary stable law

Suppose that `(Sₙ - b n) / a n` converges in distribution to a law `ν` that is not a point mass,
where `a n > 0` for large `n`, and let `g = Measure.charFunDensity ν` be the continuous density of
`ν`. Then for every `ε > 0`, for all large `n` and all `k` with `d ∣ k + n c`,

`|(a n / d) · n · P(τₖ = n) - k · g((-k - b n) / a n)| ≤ ε k`.

The law `ν` is a stable law of some index `0 < α ≤ 2`, but this is a consequence and not a
hypothesis. The norming constants `a n` and the centering constants `b n` are arbitrary. Finite
variance, where `a n = √n` and `g` is a normal density, is
`ProbabilityTheory.iIndepFun.localLimit_firstHit_gaussianPDFReal`.

## The Gaussian domain of attraction, with explicit norming

Suppose instead that the truncated second moment `L₀` of the centred law of `Y 0` is slowly varying,
which allows an infinite variance. The norming `a` is any sequence with `n L₀(a n) / a n² → v > 0`,
the centering is `n E[Y 0]`, and `g` is the density of `N(0, v)`.

For steps of mean `0`, the statement for a fixed starting point is
`n · a n · P(τₖ = n) → d k g(0) = d k / √(2πv)` along the `n` with `d ∣ k + n c`. When the variance
is infinite, `a n / √n → ∞`, so the probabilities are of smaller order than the `n ^ (-3 / 2)` of a
finite variance. For tails `x² P(|Y 0| > x) → v > 0` one can take `a n = √(n log n)`.

## Main results

In the namespace `ProbabilityTheory`:

* `iIndepFun.localLimit_firstHit_of_tendstoInDistribution`: the estimate above.
* `iIndepFun.eventually_abs_mul_measureReal_firstHit_sub_le_of_tendstoInDistribution`:
  `n · P(τₖ = n) - d (k / a n) g((-k - b n) / a n) → 0`, uniformly over the starting points
  `k ≤ A · a n` with `d ∣ k + n c`.
* `iIndepFun.tendsto_mul_measureReal_firstHit_of_tendstoInDistribution`: for a fixed starting point
  `k`, if `b n / a n → y`, then `n · a n · P(τₖ = n) → d k g(-y)` along the `n` with
  `d ∣ k + n c`.
* `iIndepFun.exists_tendsto_mul_measureReal_firstHit_of_integrable`: for integrable steps and no
  centering, the index is greater than `1` and the limit of `n · a n · P(τₖ = n)` is explicit.
* `iIndepFun.localLimit_firstHit_of_truncSecondMoment`: the local limit theorem for `τₖ`, uniformly
  in the starting point `k`, with an error proportional to `k`, for a slowly varying truncated
  second moment.
* `iIndepFun.tendsto_mul_measureReal_firstHit_of_truncSecondMoment`: the limit of
  `n · a n · P(τₖ = n)` for such steps of mean `0` and a fixed `k`.
* `iIndepFun.localLimit_firstHit_of_tendsto_sq_mul_tail` and
  `iIndepFun.tendsto_mul_measureReal_firstHit_of_tendsto_sq_mul_tail`: the same for tails of order
  `x⁻²`, at the scale `√(n log n)`.

## References

* I. Kortchemski, *A simple proof of Duquesne's theorem on contour processes of conditioned
  Galton–Watson trees*, Séminaire de Probabilités XLV (2013), for centred steps of span one in the
  domain of attraction of a stable law of index in `(1, 2]`: Lemma 3 (i), p. 550, and its proof in
  §3.3, p. 555, and Lemma 1 (i), p. 544, for the fixed starting point `k = 1`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped NNReal Topology

namespace ProbabilityTheory.iIndepFun

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℕ → Ω → ℤ} {c : ℤ} {d : ℕ}

/-! ### Convergence in distribution to a stable law -/

section TendstoInDistribution

variable [IsProbabilityMeasure P] {a b : ℕ → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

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

/-- **First passage from a fixed starting point for integrable steps, without centering.** Let `Y i`
be independent identically distributed integrable integer random variables with `Y 0 ≥ -1` almost
surely, whose law has maximal span `d` on `c + dℤ`, and let `a n > 0` for large `n`. Suppose that
`(Y 0 + ⋯ + Y (n - 1)) / a n`, without centering, converges in distribution to a law `ν` that is not
a point mass. Then `ν` is stable with an index `1 < α ≤ 2`, there is `t > 0` with
`log ∫ e^{-l x} dν(x) = t l ^ α` for `l ≥ 0`, and for every `k`, along the `n` with `d ∣ k + n c`,
`n · a n · P(τₖ = n) → d k t ^ (-1/α) / (α Γ(1 - 1/α))`, where `τₖ` is the first time at which the
walk `k + Y 0 + ⋯` is at `0`. The hypotheses imply that the steps have mean `0`. For normally
distributed `ν` of variance `v`, `α = 2`, `t = v / 2` and the limit is `d k / √(2πv)`. -/
theorem exists_tendsto_mul_measureReal_firstHit_of_integrable (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hint : Integrable (fun ω ↦ (Y 0 ω : ℝ)) P)
    (hstep : ∀ᵐ ω ∂P, -1 ≤ Y 0 ω) (hspan : (P.map (Y 0)).HasMaximalSpan c d)
    (ha : ∀ᶠ n in atTop, 0 < a n) (hν : ¬ IsDegenerate ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ range n, (Y i ω : ℝ)) / a n)
      atTop id (fun _ ↦ P) ν) :
    ∃ α ∈ Set.Ioc (1 : ℝ) 2, IsStableLawWithIndex α ν ∧ ∃ t : ℝ, 0 < t ∧
      (∀ l, 0 ≤ l → cgf id ν (-l) = t * l ^ α) ∧
      ∀ k : ℕ, Tendsto (fun n : ℕ ↦ n * a n *
          P.real {ω | (∀ s < n, 0 < (k : ℤ) + ∑ i ∈ range s, Y i ω) ∧
            (k : ℤ) + ∑ i ∈ range n, Y i ω = 0})
        (atTop ⊓ 𝓟 {n | (d : ℤ) ∣ k + n * c})
        (𝓝 (d * k * (t ^ (-1 / α) / (α * Real.Gamma (1 - 1 / α))))) := by
  have hcast : Measurable (Int.cast : ℤ → ℝ) := measurable_of_countable _
  have hleft := measureReal_lt_neg_eventuallyEq_zero (μ := P) (Y := fun ω ↦ (Y 0 ω : ℝ)) (c := -1)
    (hstep.mono fun ω hω ↦ by exact_mod_cast hω)
  obtain ⟨α, hα, hstable, t, ht, hcgf, hdens⟩ := (hindep.comp _ fun _ ↦
    hcast).exists_cgf_eq_and_charFunDensity_eq_stableDensity_of_integrable
      (fun i ↦ (hident i).comp hcast) hint ha hν hconv
      (hleft.trans_isLittleO (Asymptotics.isLittleO_zero _ _))
  refine ⟨α, hα, hstable, t, ht, hcgf, fun k ↦ ?_⟩
  have h := hindep.tendsto_mul_measureReal_firstHit_of_tendstoInDistribution hident hstep hspan ha
    hν (b := 0) (by simpa using hconv) (y := 0) (by simp) k
  rwa [neg_zero, hdens, stableDensity_zero_right hα] at h

end TendstoInDistribution

variable {v : ℝ≥0}

/-! ### Slowly varying truncated second moment -/

section TruncSecondMoment

variable {a : ℕ → ℝ}

/-- **The local limit theorem for first passage times under slow variation.** Let `Y i` be
independent identically distributed integer random variables with `Y 0 ≥ -1` almost surely, whose
law has maximal span `d` on `c + dℤ`, and such that the truncated second moment `L₀` of the law of
`Y 0 - E[Y 0]` is slowly varying. Let `n L₀(a n) / a n² → v > 0`, let `g` be the density of
`N(0, v)`, and let `τₖ` be the first time at which the walk `k + Y 0 + ⋯` is at `0`. Then for every
`ε > 0`, for all large `n` and all `k : ℕ` with `d ∣ k + n c`,
`|(a n / d) · n · P(τₖ = n) - k · g((-k - n E[Y 0]) / a n)| ≤ ε k`. -/
theorem localLimit_firstHit_of_truncSecondMoment (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hstep : ∀ᵐ ω ∂P, -1 ≤ Y 0 ω)
    (hspan : (P.map (Y 0)).HasMaximalSpan c d)
    (hL : IsRegularlyVarying 0
      (truncSecondMoment (P.map fun ω ↦ (Y 0 ω : ℝ) - ∫ ω, (Y 0 ω : ℝ) ∂P))) (hv : v ≠ 0)
    (hav : Tendsto (fun n : ℕ ↦ n * truncSecondMoment
      (P.map fun ω ↦ (Y 0 ω : ℝ) - ∫ ω, (Y 0 ω : ℝ) ∂P) (a n) / a n ^ 2) atTop (𝓝 v)) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (d : ℤ) ∣ k + n * c →
      |a n / d * n * P.real {ω | (∀ s < n, 0 < (k : ℤ) + ∑ i ∈ range s, Y i ω) ∧
          (k : ℤ) + ∑ i ∈ range n, Y i ω = 0} -
        k * gaussianPDFReal 0 v ((-k - n * ∫ ω, (Y 0 ω : ℝ) ∂P) / a n)| ≤ ε * k :=
  hindep.localLimit_firstHit_of_localLimit hident hstep
    (hindep.localLimit_lattice_of_truncSecondMoment hident hspan hL hv hav)

/-- **First passage times of a centred left-continuous walk under slow variation.** Let `Y i` be
independent identically distributed integer random variables with mean `0` and `Y 0 ≥ -1` almost
surely, whose law has maximal span `d` on `c + dℤ` and a slowly varying truncated second moment
`L₀`. Let `n L₀(a n) / a n² → v > 0`, and let `τₖ` be the first time at which the walk
`k + Y 0 + ⋯` is at `0`. Then `n · a n · P(τₖ = n) → d k g(0)` along the `n` with `d ∣ k + n c`,
where `g` is the density of `N(0, v)`. The statement is vacuous if only finitely many `n` satisfy
this condition. -/
theorem tendsto_mul_measureReal_firstHit_of_truncSecondMoment (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hstep : ∀ᵐ ω ∂P, -1 ≤ Y 0 ω)
    (hspan : (P.map (Y 0)).HasMaximalSpan c d) (hmean : P[fun ω ↦ (Y 0 ω : ℝ)] = 0)
    (hL : IsRegularlyVarying 0 (truncSecondMoment (P.map fun ω ↦ (Y 0 ω : ℝ)))) (hv : v ≠ 0)
    (hav : Tendsto (fun n : ℕ ↦ n * truncSecondMoment (P.map fun ω ↦ (Y 0 ω : ℝ)) (a n) /
      a n ^ 2) atTop (𝓝 v)) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ n * a n *
        P.real {ω | (∀ s < n, 0 < (k : ℤ) + ∑ i ∈ range s, Y i ω) ∧
          (k : ℤ) + ∑ i ∈ range n, Y i ω = 0})
      (atTop ⊓ 𝓟 {n | (d : ℤ) ∣ k + n * c}) (𝓝 (d * k * gaussianPDFReal 0 v 0)) := by
  have hmap : (P.map (Y 0)).map (fun j : ℤ ↦ (j : ℝ) - 0) = P.map fun ω ↦ (Y 0 ω : ℝ) := by
    rw [AEMeasurable.map_map_of_aemeasurable .of_discrete (hident 0).aemeasurable_fst]
    simp only [Function.comp_def, sub_zero]
  have ha : Tendsto a atTop atTop := Tendsto.atTop_of_mul_truncSecondMoment_div_sq
    (by rwa [hmap]) (NNReal.coe_ne_zero.2 hv)
  have hloc := hindep.localLimit_lattice_of_truncSecondMoment hident hspan (a := a)
    (by simpa only [hmean, sub_zero] using hL) hv (by simpa only [hmean, sub_zero] using hav)
  simp only [hmean, mul_zero] at hloc
  simpa using hindep.tendsto_mul_measureReal_firstHit_of_localLimit hident hstep ha (b := 0)
    (y := 0) (by simp) (contDiff_gaussianPDFReal 0 v (n := 0)).continuous.continuousAt hloc k

end TruncSecondMoment

/-! ### Tails of order `x⁻²` -/

/-- **The local limit theorem for first passage times, for tails of order `x⁻²`.** Let `Y i` be
independent identically distributed integer random variables with `Y 0 ≥ -1` almost surely, whose
law has maximal span `d` on `c + dℤ`, with `x² P(|Y 0| > x) → v > 0` as `x → ∞`. Let `g` be the
density of `N(0, v)`, and let `τₖ` be the first time at which the walk `k + Y 0 + ⋯` is at `0`. Then
for every `ε > 0`, for all large `n` and all `k : ℕ` with `d ∣ k + n c`,
`|(√(n log n) / d) · n · P(τₖ = n) - k · g((-k - n E[Y 0]) / √(n log n))| ≤ ε k`. -/
theorem localLimit_firstHit_of_tendsto_sq_mul_tail (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hstep : ∀ᵐ ω ∂P, -1 ≤ Y 0 ω)
    (hspan : (P.map (Y 0)).HasMaximalSpan c d) (hv : v ≠ 0)
    (htail : Tendsto (fun x : ℝ ↦ x ^ 2 * P.real {ω | x < |(Y 0 ω : ℝ)|}) atTop (𝓝 v)) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (d : ℤ) ∣ k + n * c →
      |√(n * Real.log n) / d * n *
          P.real {ω | (∀ s < n, 0 < (k : ℤ) + ∑ i ∈ range s, Y i ω) ∧
            (k : ℤ) + ∑ i ∈ range n, Y i ω = 0} -
        k * gaussianPDFReal 0 v ((-k - n * ∫ ω, (Y 0 ω : ℝ) ∂P) / √(n * Real.log n))| ≤ ε * k := by
  have := hindep.isProbabilityMeasure
  have hY0 : AEMeasurable (fun ω ↦ (Y 0 ω : ℝ)) P :=
    (measurable_of_countable (Int.cast : ℤ → ℝ)).comp_aemeasurable (hident 0).aemeasurable_fst
  have hcentred : Tendsto (fun x : ℝ ↦ x ^ 2 *
      (P.map fun ω ↦ (Y 0 ω : ℝ) - ∫ ω, (Y 0 ω : ℝ) ∂P).real {y | x < |y|}) atTop (𝓝 v) := by
    simpa using hY0.tendsto_rpow_mul_measureReal_map_sub_const two_pos (by simpa using htail)
      (∫ ω, (Y 0 ω : ℝ) ∂P)
  exact hindep.localLimit_firstHit_of_truncSecondMoment hident hstep hspan
    (hcentred.isRegularlyVarying_truncSecondMoment (NNReal.coe_ne_zero.2 hv)) hv
    hcentred.natCast_mul_truncSecondMoment_sqrt_mul_log_div_sq

/-- **First passage times of a centred left-continuous walk with tails of order `x⁻²`.** Let `Y i`
be independent identically distributed integer random variables with mean `0` and `Y 0 ≥ -1` almost
surely, whose law has maximal span `d` on `c + dℤ`, with `x² P(|Y 0| > x) → v > 0` as `x → ∞`. Let
`τₖ` be the first time at which the walk `k + Y 0 + ⋯` is at `0`. Then
`n · √(n log n) · P(τₖ = n) → d k g(0)` along the `n` with `d ∣ k + n c`, where `g` is the density
of `N(0, v)`. The statement is vacuous if only finitely many `n` satisfy this condition. -/
theorem tendsto_mul_measureReal_firstHit_of_tendsto_sq_mul_tail (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hstep : ∀ᵐ ω ∂P, -1 ≤ Y 0 ω)
    (hspan : (P.map (Y 0)).HasMaximalSpan c d) (hmean : P[fun ω ↦ (Y 0 ω : ℝ)] = 0) (hv : v ≠ 0)
    (htail : Tendsto (fun x : ℝ ↦ x ^ 2 * P.real {ω | x < |(Y 0 ω : ℝ)|}) atTop (𝓝 v)) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ n * √(n * Real.log n) *
        P.real {ω | (∀ s < n, 0 < (k : ℤ) + ∑ i ∈ range s, Y i ω) ∧
          (k : ℤ) + ∑ i ∈ range n, Y i ω = 0})
      (atTop ⊓ 𝓟 {n | (d : ℤ) ∣ k + n * c}) (𝓝 (d * k * gaussianPDFReal 0 v 0)) := by
  have := hindep.isProbabilityMeasure
  have hY0 : AEMeasurable (fun ω ↦ (Y 0 ω : ℝ)) P :=
    (measurable_of_countable (Int.cast : ℤ → ℝ)).comp_aemeasurable (hident 0).aemeasurable_fst
  have hlaw : Tendsto (fun x : ℝ ↦ x ^ 2 * (P.map fun ω ↦ (Y 0 ω : ℝ)).real {y | x < |y|}) atTop
      (𝓝 v) := by
    simpa using hY0.tendsto_rpow_mul_measureReal_map_sub_const two_pos (by simpa using htail) 0
  exact hindep.tendsto_mul_measureReal_firstHit_of_truncSecondMoment hident hstep hspan hmean
    (hlaw.isRegularlyVarying_truncSecondMoment (NNReal.coe_ne_zero.2 hv)) hv
    hlaw.natCast_mul_truncSecondMoment_sqrt_mul_log_div_sq k

end ProbabilityTheory.iIndepFun
