/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.Asymptotics.RegularVariation.LocalEstimate
import TauCeti.Analysis.Asymptotics.RegularVariation.Sequence
import TauCeti.Probability.Distributions.Gaussian.Smooth

/-!
# Exchanging time and space in a Gaussian local estimate

This is the case of the scale `√n` and of a Gaussian density in
`TauCeti.IsRegularlyVarying.eventually_forall_abs_mul_sub_rpow_mul_le`. Let `p k n` be real numbers
indexed by a starting point `k` and a time `n`, with `p k n = 0` for `n < k`, and let `v > 0`. An
estimate of `p k n` as `n → ∞`, uniform in `k`, by the density of `N(0, s)` at `(v n - k) / √n`,
gives one as `k → ∞`, uniform in `n`, by the density of `N(0, s / v ^ 3)` at `(n - k / v) / √k`.

For a random walk with integer steps that are at least `-1`, of mean `-v` and variance `s`, started
at `k`, this passes from its position at time `n` to its first passage time at `0`: the latter has
mean `k / v` and variance `k s / v ^ 3`.

## Main results

* `TauCeti.Probability.eventually_forall_abs_sqrt_mul_sub_gaussianPDFReal_le`: the estimate as
  `k → ∞`.
-/

public section

open Filter ProbabilityTheory
open scoped NNReal Topology

namespace TauCeti.Probability

/-- **Exchanging time and space at the scale `√n`, with Gaussian limits.** Let `v > 0` and let `s`
and `d` be real numbers. Let `p k n` be real numbers with `p k n = 0` for `n < k`. Suppose that for
every `ε > 0`, for all large `n` and all `k`,
`|(√n / d) · n · p k n - k g((v n - k) / √n)| ≤ ε k`, where `g` is the density of `N(0, s)`. Then
`(√k / d) · p k n - h((n - k / v) / √k) → 0` as `k → ∞`, uniformly in `n`, where `h` is the density
of `N(0, s / v ^ 3)`. The hypotheses and the conclusion can be restricted to the pairs
`(k, n)` with `Q k n`. For `s ≤ 0` the variances are `0` and `g = h = 0`, by the convention of
`gaussianPDFReal`. -/
theorem eventually_forall_abs_sqrt_mul_sub_gaussianPDFReal_le {p : ℕ → ℕ → ℝ} {Q : ℕ → ℕ → Prop}
    {v s d : ℝ} (hv : 0 < v) (hp0 : ∀ k n, Q k n → n < k → p k n = 0)
    (hp : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, Q k n →
      |√(n : ℝ) / d * n * p k n -
        k * gaussianPDFReal 0 s.toNNReal ((v * n - k) / √(n : ℝ))| ≤ ε * k) :
    ∀ ε > 0, ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, Q k n →
      |√(k : ℝ) / d * p k n -
        gaussianPDFReal 0 (s / v ^ 3).toNNReal ((n - k / v) / √(k : ℝ))| ≤ ε := by
  have hrv : IsRegularlyVarying (1 / 2) fun x ↦ √(⌈x⌉₊ : ℝ) :=
    isRegularlyVarying_natCeil_of_tendsto_div (a := fun n ↦ √(n : ℝ))
      ((eventually_gt_atTop 0).mono fun n hn ↦ by positivity) fun x _ m n _ hmn ↦ by
        simpa only [← Real.sqrt_eq_rpow, Real.sqrt_div (Nat.cast_nonneg _)] using hmn.sqrt
  have hpow : (v ^ (1 + 1 / 2 : ℝ)) ^ 2 = v ^ 3 := by
    rw [← Real.rpow_mul_natCast hv.le, ← Real.rpow_natCast]
    norm_num
  have h := hrv.eventually_forall_abs_mul_sub_rpow_mul_le (by norm_num)
    (by simpa using hrv.isLittleO_rpow_of_natCeil (σ := 1) (by norm_num)) hv
    (contDiff_gaussianPDFReal 0 s.toNNReal (n := 0)).continuous
    (tendsto_gaussianPDFReal_cocompact 0 s.toNNReal) hp0 hp
  have hc : 0 < v ^ (1 + 1 / 2 : ℝ) := by positivity
  -- The dilation by `v ^ (3 / 2)` divides the variance by `v ^ 3`.
  have hscale (x : ℝ) : v ^ (1 + 1 / 2 : ℝ) * gaussianPDFReal 0 s.toNNReal
      (v ^ (1 + 1 / 2 : ℝ) * x) = gaussianPDFReal 0 (s / v ^ 3).toNNReal x := by
    have := gaussianPDFReal_zero_toNNReal_sq_mul_mul hc (s / v ^ 3) x
    rw [hpow, mul_div_cancel₀ s (by positivity)] at this
    rw [this, mul_inv_cancel_left₀ hc.ne']
  simpa only [hscale] using h

end TauCeti.Probability
