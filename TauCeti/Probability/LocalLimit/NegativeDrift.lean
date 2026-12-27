/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
public import TauCeti.Probability.LocalLimit.MaximalSpan.Basic
import TauCeti.Analysis.Asymptotics.RegularVariation.LocalEstimate
import TauCeti.Probability.Distributions.Gaussian.LocalEstimate
import TauCeti.Probability.LocalLimit.FirstHit
import TauCeti.Probability.RandomWalk.HittingTime

/-!
# First passage of left-continuous walks with negative drift, from high starting points

Let `Y 0, Y 1, …` be independent identically distributed integer random variables with
`Y 0 ≥ -1` almost surely and mean `-v < 0`, and let `Sₙ = Y 0 + ⋯ + Y (n - 1)`. Write `τₖ` for the
first time at which the walk `k + Sₙ`, started at `k ∈ ℕ`, is at `0`. The walk goes down at speed
`v`, so `τₖ` is close to `k / v` for large `k`. The theorems of this file give the local behaviour
of `τₖ` around `k / v` as `k → ∞`, uniformly over all times `n`.

Suppose that `Y 0` has variance `σ² < ∞` and that its law has maximal span `d` on `c + dℤ`. Then,
uniformly over the `n` with `d ∣ k + n c`,

`(√k / d) · P(τₖ = n) - h((n - k / v) / √k) → 0` as `k → ∞`,

where `h` is the density of `N(0, σ² / v ^ 3)`. More generally, a local limit theorem for `Sₙ` with
norming `a n = o(n)`, regularly varying of index `ρ > -1`, and with a continuous limit function `g`
that tends to `0` at infinity gives

`(a k / d) · P(τₖ = n) - v ^ (1 + ρ) g(v ^ (1 + ρ) (n - k / v) / a k) → 0` as `k → ∞`.

Since `τₖ` is a sum of `k` independent copies of `τ₁`, these are local limit theorems for sums of
independent variables. They are deduced here from the local limit theorem for `Sₙ`, without a study
of the law of `τ₁`.

In all statements `{τₖ = n}` is written out as the event that `k + S_s > 0` for all `s < n` and
`k + Sₙ = 0`. The two events agree almost surely, since almost surely the walk does not jump over
`0`.

## Proof

By the hitting-time theorem `n · P(τₖ = n) = k · P(Sₙ = -k)`, a local limit theorem for `Sₙ` gives
an estimate of `P(τₖ = n)` as `n → ∞`, uniform in `k`
(`ProbabilityTheory.iIndepFun.localLimit_firstHit_of_localLimit`), and
`TauCeti.IsRegularlyVarying.eventually_forall_abs_mul_sub_rpow_mul_le` turns it into an estimate as
`k → ∞`, uniform in `n`. Times `n < k` play no role, since the walk goes down by at most one unit at
a time.

## Main results

* `ProbabilityTheory.iIndepFun.localLimit_firstHit_atTop_of_localLimit`: the estimate as `k → ∞`
  from a local limit theorem for `Sₙ` with centering `-n v`.
* `ProbabilityTheory.iIndepFun.localLimit_firstHit_atTop_gaussianPDFReal`: the case of the scale
  `√n`, for all steps of negative mean.

For steps in the domain of attraction of a stable law of index `α > 1`, see
`ProbabilityTheory.iIndepFun.localLimit_firstHit_atTop_of_tendstoInDistribution`.

## References

* I. Kortchemski, *A simple proof of Duquesne's theorem on contour processes of conditioned
  Galton–Watson trees*, Séminaire de Probabilités XLV (2013), Lemma 3 (i), p. 550, and its proof in
  §3.3, p. 555, for the estimate as `n → ∞`, for centred steps.
* I. A. Ibragimov and Yu. V. Linnik, *Independent and Stationary Sequences of Random Variables*,
  Wolters–Noordhoff, 1971, Theorem 4.2.1, p. 121, for the general local limit theorem in a stable
  domain of attraction, which applies to `τₖ` as a sum of `k` independent copies of `τ₁`.
-/

public section

open Asymptotics Filter Finset MeasureTheory TauCeti TauCeti.Probability
open scoped Topology

namespace ProbabilityTheory.iIndepFun

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℕ → Ω → ℤ} {c : ℤ} {d : ℕ}

/-- **From a local limit theorem to first passage times of high starting points.** Let `Y i` be
independent identically distributed integer random variables with `Y 0 ≥ -1` almost surely, let
`Sₙ = Y 0 + ⋯ + Y (n - 1)`, and let `τₖ` be the first time at which the walk `k + Sₙ` is at `0`. Let
`v > 0`, let `a n = o(n)` be regularly varying of index `ρ > -1`, and let `g` be a continuous
function that tends to `0` at infinity. Suppose that, uniformly over the integers `j ∈ n c + dℤ`,
`(a n / d) · P(Sₙ = j) - g((j + n v) / a n) → 0` as `n → ∞`. Then, uniformly over the `n` with
`d ∣ k + n c`, `(a k / d) · P(τₖ = n) - v ^ (1 + ρ) g(v ^ (1 + ρ) (n - k / v) / a k) → 0` as
`k → ∞`. -/
theorem localLimit_firstHit_atTop_of_localLimit (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hstep : ∀ᵐ ω ∂P, -1 ≤ Y 0 ω)
    {a : ℕ → ℝ} {g : ℝ → ℝ} {v ρ : ℝ} (ha : IsRegularlyVarying ρ fun x ↦ a ⌈x⌉₊) (hρ : -1 < ρ)
    (hao : a =o[atTop] fun n ↦ (n : ℝ)) (hv : 0 < v) (hg : Continuous g)
    (hg0 : Tendsto g (cocompact ℝ) (𝓝 0))
    (hloc : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ j : ℤ, (d : ℤ) ∣ j - n * c →
      |a n / d * P.real {ω | ∑ i ∈ range n, Y i ω = j} - g ((j + n * v) / a n)| ≤ ε) :
    ∀ ε > 0, ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, (d : ℤ) ∣ k + n * c →
      |a k / d * P.real {ω | (∀ s < n, 0 < (k : ℤ) + ∑ i ∈ range s, Y i ω) ∧
          (k : ℤ) + ∑ i ∈ range n, Y i ω = 0} -
        v ^ (1 + ρ) * g (v ^ (1 + ρ) * ((n - k / v) / a k))| ≤ ε := by
  have hhit := hindep.localLimit_firstHit_of_localLimit (b := fun n ↦ -(n * v)) hident hstep
    (by simpa only [sub_neg_eq_add] using hloc)
  exact ha.eventually_forall_abs_mul_sub_rpow_mul_le hρ hao hv hg hg0
    (fun k n _ hnk ↦ measureReal_firstHit_eq_zero_of_lt
      (fun i _ ↦ (hident i).symm.ae_snd .of_discrete hstep) hnk)
    fun ε hε ↦ (hhit ε hε).mono fun n hn k hk ↦ by
      convert hn k hk using 5
      ring

/-- **First passage times of a walk with negative drift, from high starting points.** Let `Y i` be
independent identically distributed integer random variables with `Y 0 ≥ -1` almost surely, whose
law has maximal span `d` on `c + dℤ`, with mean `-v < 0` and variance `σ²`. Let `τₖ` be the first
time at which the walk `k + Y 0 + ⋯` is at `0`. Then, as `k → ∞`, uniformly over the `n` with
`d ∣ k + n c`, `(√k / d) · P(τₖ = n) - h((n - k / v) / √k) → 0`, where `h` is the density of
`N(0, σ² / v ^ 3)`. No second moment is assumed: if `Y 0` is not square integrable, then `σ² = 0` by
the convention of `variance`, and `h = 0`. -/
theorem localLimit_firstHit_atTop_gaussianPDFReal (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hstep : ∀ᵐ ω ∂P, -1 ≤ Y 0 ω)
    (hspan : (P.map (Y 0)).HasMaximalSpan c d) (hmean : P[fun ω ↦ (Y 0 ω : ℝ)] < 0) :
    ∀ ε > 0, ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, (d : ℤ) ∣ k + n * c →
      |√(k : ℝ) / d * P.real {ω | (∀ s < n, 0 < (k : ℤ) + ∑ i ∈ range s, Y i ω) ∧
          (k : ℤ) + ∑ i ∈ range n, Y i ω = 0} -
        gaussianPDFReal 0
          (Var[fun ω ↦ (Y 0 ω : ℝ); P] / (-P[fun ω ↦ (Y 0 ω : ℝ)]) ^ 3).toNNReal
          ((n - k / (-P[fun ω ↦ (Y 0 ω : ℝ)])) / √(k : ℝ))| ≤ ε := by
  have hhit := hindep.localLimit_firstHit_gaussianPDFReal hident hstep hspan
  exact eventually_forall_abs_sqrt_mul_sub_gaussianPDFReal_le (neg_pos.2 hmean)
    (fun k n _ hnk ↦ measureReal_firstHit_eq_zero_of_lt
      (fun i _ ↦ (hident i).symm.ae_snd .of_discrete hstep) hnk)
    fun ε hε ↦ (hhit ε hε).mono fun n hn k hk ↦ by
      convert hn k hk using 5
      ring

end ProbabilityTheory.iIndepFun
