/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.Asymptotics.RegularVariation.TruncatedMoment
public import TauCeti.Analysis.Bochner.CharFun.Inversion
public import TauCeti.MeasureTheory.Measure.Dirac
public import TauCeti.Probability.InfinitelyDivisible.Stable
public import TauCeti.Probability.LocalLimit.MaximalSpan.Basic
import TauCeti.Probability.Distributions.Gaussian.Smooth
import TauCeti.Probability.Distributions.Stable.Classification
import TauCeti.Probability.Distributions.Stable.Support
import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Centering
import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Norming
import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Tails
import TauCeti.Probability.LocalLimit.FirstHit
import TauCeti.Probability.LocalLimit.Lattice.Basic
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

If the index is `α < 1`, then no centering is needed, and for a fixed `k` the limit of
`n · a n · P(τₖ = n)` is `0`, with no condition on the maximal span.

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
* `iIndepFun.tendsto_mul_measureReal_firstHit_nhds_zero_of_lt_one`: for a stable law of index
  `α < 1` and a fixed starting point `k`, `n · a n · P(τₖ = n) → 0`.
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

/-- **First passage from a fixed starting point, below index one.** Let `Y i` be independent
identically distributed integer random variables with `Y 0 ≥ -1` almost surely, and let `a n > 0`
for large `n`. Suppose that `(Y 0 + ⋯ + Y (n - 1) - b n) / a n` converges in distribution to a
stable law of index `α < 1`, and let `τₖ` be the first time at which the walk `k + Y 0 + ⋯` is at
`0`. Then `n · a n · P(τₖ = n) → 0`, for every centering `b n` and along all `n`.

By `tendsto_mul_measureReal_firstHit_of_tendstoInDistribution`, the limit is a multiple of the
density of the stable law at its `S₁` location. The steps are bounded below, so the skewness is `1`,
and for `α < 1` this point is the left end of the support, where the density vanishes. -/
theorem tendsto_mul_measureReal_firstHit_nhds_zero_of_lt_one (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hstep : ∀ᵐ ω ∂P, -1 ≤ Y 0 ω)
    (ha : ∀ᶠ n in atTop, 0 < a n) {α : ℝ} (hν : IsStableLawWithIndex α ν) (hα : α < 1)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ range n, (Y i ω : ℝ) - b n) / a n)
      atTop id (fun _ ↦ P) ν) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ n * a n * P.real {ω | (∀ s < n, 0 < (k : ℤ) + ∑ i ∈ range s, Y i ω) ∧
        (k : ℤ) + ∑ i ∈ range n, Y i ω = 0}) atTop (𝓝 0) := by
  have hcast : Measurable (Int.cast : ℤ → ℝ) := measurable_of_countable _
  have hindep' := hindep.comp _ fun _ ↦ hcast
  have hident' (i : ℕ) := (hident i).comp hcast
  -- The limit law has skewness `1`, since the steps are bounded below.
  obtain ⟨α', hα', s, hs, m, rfl⟩ := hindep'.exists_eq_stableMeasure_one_skew_of_ae_le hident' ha
    hν.not_isDegenerate hconv (c := -1) (hstep.mono fun ω hω ↦ by
      simpa using (Int.cast_le (R := ℝ)).2 hω)
  obtain rfl := hν.index_unique (isStableLawWithIndex_stableMeasure hα' (by simp) hs m)
  obtain ⟨c, d, hspan⟩ := hconv.exists_hasMaximalSpan hident hν.not_isDegenerate
  have h := hindep.tendsto_mul_measureReal_firstHit_of_tendstoInDistribution hident hstep hspan ha
    hν.not_isDegenerate hconv
    (hindep'.tendsto_centering_div_norming_of_lt_one hident' ha hα hs.ne' hconv) k
  have h0 : stablePDFReal α 1 s m (stableS1Location α 1 s m) = 0 :=
    ((stablePDFReal_nonneg _ _ _ _ _).eq_of_not_lt fun h ↦ lt_irrefl _
      ((stablePDFReal_one_pos_iff_of_lt_one ⟨hα'.1, hα⟩ hs m _).1 h)).symm
  rw [← stablePDFReal_def, neg_neg, h0, mul_zero, tendsto_inf_principal_nhds_iff_of_forall_eq] at h
  · exact h
  -- The walk cannot be at `0` at the other times `n`.
  intro n hn
  have hn' : ¬ (d : ℤ) ∣ -k - n * c := fun hdvd ↦ hn (by
    simpa [sub_eq_add_neg, add_comm] using hdvd.neg_right)
  have hzero := measureReal_sum_eq_zero_of_not_dvd hident (ae_iff.1 hspan.ae_dvd_sub) hn'
  exact mul_eq_zero_of_right _
    (measureReal_mono_null (fun ω hω ↦ eq_neg_of_add_eq_zero_right hω.2) hzero)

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
