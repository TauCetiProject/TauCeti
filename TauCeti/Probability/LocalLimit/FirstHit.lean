/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.IdentDistrib
public import TauCeti.Probability.LocalLimit.MaximalSpan.Basic
import TauCeti.Probability.Distributions.Gaussian.Smooth
import TauCeti.Probability.LocalLimit.RealLattice
import TauCeti.Probability.RandomWalk.HittingTime

/-!
# Local limit theorems for the first passage of left-continuous walks

Let `Y 0, Y 1, …` be independent identically distributed integer random variables with
`Y 0 ≥ -1` almost surely, and let `Sₙ = Y 0 + ⋯ + Y (n - 1)`. The walk `k + Sₙ` started at
`k ∈ ℕ` moves down by at most one unit at a time. Write `τₖ` for the first time at which it is
at `0`. The hitting-time theorem `n · P(τₖ = n) = k · P(Sₙ = -k)` turns a local limit theorem for
`Sₙ` into one for `τₖ`: if `(a n / d) · P(Sₙ = j)` is uniformly close to `g((j - b n) / a n)` over
the integers `j ∈ n c + dℤ`, then

`|(a n / d) · n · P(τₖ = n) - k · g((-k - b n) / a n)| ≤ ε k`

for every `ε > 0`, all large `n` and all `k` with `d ∣ k + n c`. The error is proportional to `k`,
so the estimate is informative both for fixed `k` and for `k` of the order of `a n`.

The transfer does not depend on the norming `a`, the centering `b` or the function `g`. For steps of
maximal span `d` on `c + dℤ` the local limit theorem for `Sₙ` holds at the scale `√n` without any
moment hypothesis, and so does the resulting estimate for `τₖ`. For centred steps of variance
`σ² ∈ (0, ∞)` it gives `n ^ (3 / 2) · P(τₖ = n) → d k / √(2πσ²)` along the `n` with
`d ∣ k + n c`. For `k = 1` and steps `ξ - 1`, with `ξ` the number of children in a critical
Galton–Watson tree, `τ₁` has the law of the number of vertices of the tree.

In all statements `{τₖ = n}` is written out as the event that `k + S_s > 0` for all `s < n` and
`k + Sₙ = 0`. The two events agree almost surely, since almost surely the walk does not jump over
`0`.

## Main results

The first three theorems assume the local limit theorem for `Sₙ`, in the form above.

* `ProbabilityTheory.iIndepFun.localLimit_firstHit_of_localLimit`: the local limit theorem for `τₖ`
  from the one for `Sₙ`, with an arbitrary norming, centering and limit function.
* `ProbabilityTheory.iIndepFun.eventually_abs_mul_measureReal_firstHit_sub_le_of_localLimit`:
  for `d ≠ 0`, uniformly over the starting points `k ≤ A · a n` with `d ∣ k + n c`,
  `n · P(τₖ = n) - d (k / a n) g((-k - b n) / a n) → 0`.
* `ProbabilityTheory.iIndepFun.tendsto_mul_measureReal_firstHit_of_localLimit`: for a fixed starting
  point `k`, if `a n → ∞`, `b n / a n → y` and `g` is continuous at `-y`, then
  `n · a n · P(τₖ = n) → d k g(-y)` along the `n` with `d ∣ k + n c`.
* `ProbabilityTheory.iIndepFun.localLimit_firstHit_gaussianPDFReal`: the first statement at the
  scale `√n`, for steps of maximal span `d` on `c + dℤ`, with centering `n` times the mean and `g`
  the density of the centred normal law with the variance of the steps (`g = 0` if the steps are
  not square integrable).
* `ProbabilityTheory.iIndepFun.tendsto_mul_sqrt_mul_measureReal_firstHit`: the third statement at
  the scale `√n`, for steps of maximal span `d` on `c + dℤ` and mean `0`:
  `n · √n · P(τₖ = n) → d k g(0)` along the `n` with `d ∣ k + n c`, with the same `g`.

The third statement follows from the first by `Filter.Tendsto.natCast_mul_mul_of_abs_sub_le`, which
applies to any sequence of probabilities with an estimate of this form.

## References

* I. Kortchemski, *A simple proof of Duquesne's theorem on contour processes of conditioned
  Galton–Watson trees*, Séminaire de Probabilités XLV (2013), for steps of span one in the domain
  of attraction of a stable law of index in `(1, 2]`: Lemma 3 (i), p. 550, and its proof in §3.3,
  p. 555, and Lemma 1 (i), p. 544, for the fixed starting point `k = 1`.
* R. van der Hofstad, *Random Graphs and Complex Networks*, Volume 1, Theorem 3.14, for the
  hitting-time theorem.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

/-- **From an estimate with error proportional to `k` to a limit.** Let `d ≠ 0` and `z n → z₀`, and
suppose that for every `ε > 0`, eventually `|(a n / d) · n · p n - k · z n| ≤ ε k`. Then
`n · a n · p n → d k z₀`. The local limit theorems for first passage times and for sizes of forests
have this form for a fixed starting point or a fixed number of trees `k`, with `p n` the probability
of the value `n` and `l` the filter `n → ∞` along a residue class. -/
theorem Filter.Tendsto.natCast_mul_mul_of_abs_sub_le {l : Filter ℕ} {a p z : ℕ → ℝ} {d k z₀ : ℝ}
    (hz : Tendsto z l (𝓝 z₀)) (hd : d ≠ 0)
    (h : ∀ ε > 0, ∀ᶠ n : ℕ in l, |a n / d * n * p n - k * z n| ≤ ε * k) :
    Tendsto (fun n : ℕ ↦ n * a n * p n) l (𝓝 (d * k * z₀)) := by
  have hsub : (fun n : ℕ ↦ a n / d * n * p n - k * z n) =o[l] fun _ ↦ k :=
    Asymptotics.isLittleO_iff.2 fun ε hε ↦ (h ε hε).mono fun n hn ↦
      hn.trans (mul_le_mul_of_nonneg_left (le_abs_self k) hε.le)
  have hlim := ((hsub.tendsto_zero_of_tendsto tendsto_const_nhds).add (hz.const_mul k)).const_mul d
  simp only [sub_add_cancel, zero_add, ← mul_assoc] at hlim
  refine hlim.congr fun n ↦ ?_
  field_simp

namespace ProbabilityTheory.iIndepFun

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℕ → Ω → ℤ} {c : ℤ} {d : ℕ}

section Transfer

variable {a b : ℕ → ℝ} {g : ℝ → ℝ}

/-- **From the local limit theorem for a walk to that for its first passage times.** Let `Y i` be
independent identically distributed integer random variables with `Y 0 ≥ -1` almost surely.
Suppose that, uniformly over the integers `j` in `n c + dℤ`,
`(a n / d) · P(Y 0 + ⋯ + Y (n - 1) = j) - g((j - b n) / a n) → 0`.
Let `τₖ` be the first time at which the walk `k + Y 0 + ⋯` is at `0`. Then for every `ε > 0`, for
all large `n` and all `k : ℕ` with `d ∣ k + n c`,
`|(a n / d) · n · P(τₖ = n) - k · g((-k - b n) / a n)| ≤ ε k`. -/
theorem localLimit_firstHit_of_localLimit (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hstep : ∀ᵐ ω ∂P, -1 ≤ Y 0 ω)
    (hloc : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ j : ℤ, (d : ℤ) ∣ j - n * c →
      |a n / d * P.real {ω | ∑ i ∈ range n, Y i ω = j} - g ((j - b n) / a n)| ≤ ε) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (d : ℤ) ∣ k + n * c →
      |a n / d * n * P.real {ω | (∀ s < n, 0 < (k : ℤ) + ∑ i ∈ range s, Y i ω) ∧
          (k : ℤ) + ∑ i ∈ range n, Y i ω = 0} - k * g ((-k - b n) / a n)| ≤ ε * k := by
  intro ε hε
  filter_upwards [hloc ε hε] with n hn k hk
  have h := hn (-k) (by rwa [← dvd_neg, neg_sub, sub_neg_eq_add, add_comm])
  push_cast at h
  have hhit := hindep.natCast_mul_measureReal_firstHit_eq hident hstep k n
  -- By the hitting-time theorem the error for `τₖ` is `k` times the error for `Sₙ` at `-k`.
  calc _ = |k * (a n / d * P.real {ω | ∑ i ∈ range n, Y i ω = -k} - g ((-k - b n) / a n))| := by
        congr 1
        linear_combination a n / d * hhit
    _ = k * |a n / d * P.real {ω | ∑ i ∈ range n, Y i ω = -k} - g ((-k - b n) / a n)| := by
        rw [abs_mul, Nat.abs_cast]
    _ ≤ ε * k := by
        rw [mul_comm ε]
        gcongr

/-- **First passage from starting points of the order of the norming constants.** Under the
hypotheses of `localLimit_firstHit_of_localLimit`, with `d ≠ 0`,
`n · P(τₖ = n) - d (k / a n) g((-k - b n) / a n) → 0` uniformly over the `k ≤ A · a n` with
`d ∣ k + n c`, for every real `A`. -/
theorem eventually_abs_mul_measureReal_firstHit_sub_le_of_localLimit (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hstep : ∀ᵐ ω ∂P, -1 ≤ Y 0 ω) (hd : d ≠ 0)
    (hloc : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ j : ℤ, (d : ℤ) ∣ j - n * c →
      |a n / d * P.real {ω | ∑ i ∈ range n, Y i ω = j} - g ((j - b n) / a n)| ≤ ε) (A : ℝ) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (d : ℤ) ∣ k + n * c → k ≤ A * a n →
      |n * P.real {ω | (∀ s < n, 0 < (k : ℤ) + ∑ i ∈ range s, Y i ω) ∧
          (k : ℤ) + ∑ i ∈ range n, Y i ω = 0} - d * (k / a n) * g ((-k - b n) / a n)| ≤ ε := by
  intro ε hε
  filter_upwards [hindep.localLimit_firstHit_of_localLimit hident hstep hloc
    (ε / (d * (|A| + 1))) (by positivity)] with n hn k hk hkA
  rcases eq_or_ne (a n) 0 with han | han
  · -- Only `k = 0` satisfies `k ≤ A · 0`.
    obtain rfl : k = 0 := by simpa [han] using hkA
    rw [hindep.natCast_mul_measureReal_firstHit_eq hident hstep]
    simpa using hε.le
  specialize hn k hk
  generalize P.real _ = p at hn ⊢
  generalize g _ = z at hn ⊢
  have hkA' : (k : ℝ) ≤ (|A| + 1) * |a n| := by
    refine hkA.trans ((le_abs_self _).trans ?_)
    rw [abs_mul]
    gcongr
    exact (lt_add_one _).le
  calc |n * p - d * (k / a n) * z| = |d / a n * (a n / d * n * p - k * z)| := by
        congr 1
        field_simp
    _ = d / |a n| * |a n / d * n * p - k * z| := by rw [abs_mul, abs_div, Nat.abs_cast]
    _ ≤ d / |a n| * (ε / (d * (|A| + 1)) * ((|A| + 1) * |a n|)) := by
        gcongr
        exact hn.trans (by gcongr)
    _ = ε := by field_simp

/-- **First passage from a fixed starting point.** Under the hypotheses of
`localLimit_firstHit_of_localLimit`, with `a n → ∞`, `b n / a n → y` and `g` continuous at `-y`,
`n · a n · P(τₖ = n) → d k g(-y)` along the `n` with `d ∣ k + n c`. The statement is vacuous if
only finitely many `n` satisfy this condition. -/
theorem tendsto_mul_measureReal_firstHit_of_localLimit (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hstep : ∀ᵐ ω ∂P, -1 ≤ Y 0 ω)
    (ha : Tendsto a atTop atTop) {y : ℝ} (hb : Tendsto (fun n ↦ b n / a n) atTop (𝓝 y))
    (hg : ContinuousAt g (-y))
    (hloc : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ j : ℤ, (d : ℤ) ∣ j - n * c →
      |a n / d * P.real {ω | ∑ i ∈ range n, Y i ω = j} - g ((j - b n) / a n)| ≤ ε) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ n * a n * P.real {ω | (∀ s < n, 0 < (k : ℤ) + ∑ i ∈ range s, Y i ω) ∧
        (k : ℤ) + ∑ i ∈ range n, Y i ω = 0})
      (atTop ⊓ 𝓟 {n | (d : ℤ) ∣ k + n * c}) (𝓝 (d * k * g (-y))) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- The walk starts at `0`, so both sides vanish.
    simp only [mul_right_comm _ (a _), hindep.natCast_mul_measureReal_firstHit_eq hident hstep]
    simpa using tendsto_const_nhds
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · -- For `d = 0` the condition is `k + n c = 0`, which fails for `n > k`.
    have hbot : atTop ⊓ 𝓟 {n : ℕ | ((0 : ℕ) : ℤ) ∣ k + n * c} = ⊥ := by
      refine inf_principal_eq_bot.2 ?_
      filter_upwards [eventually_gt_atTop k] with n hn hdvd
      have hdvd : (k : ℤ) + n * c = 0 := by simpa using hdvd
      have : (n : ℤ) ∣ k := ⟨-c, by linear_combination hdvd⟩
      exact hn.not_ge (Nat.le_of_dvd hk (Int.natCast_dvd_natCast.1 this))
    rw [hbot]
    exact tendsto_bot
  have hx : Tendsto (fun n ↦ (-k - b n) / a n) atTop (𝓝 (-y)) := by
    simpa [sub_div] using (ha.const_div_atTop (-(k : ℝ))).sub hb
  exact ((hg.tendsto.comp hx).mono_left inf_le_left).natCast_mul_mul_of_abs_sub_le
    (Nat.cast_ne_zero.2 hd.ne') fun ε hε ↦ eventually_inf_principal.2 <|
      (hindep.localLimit_firstHit_of_localLimit hident hstep hloc ε hε).mono fun _ hn ↦ hn k

end Transfer

/-- The local limit theorem for integer laws of maximal span `d` on `c + dℤ`, stated at the integers
`j` with `d ∣ j - n c`, the form in which the transfer to first passage times takes it. -/
private theorem localLimit_of_hasMaximalSpan (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hspan : (P.map (Y 0)).HasMaximalSpan c d) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ j : ℤ, (d : ℤ) ∣ j - n * c →
      |√(n : ℝ) / d * P.real {ω | ∑ i ∈ range n, Y i ω = j} -
        gaussianPDFReal 0 (Var[fun ω ↦ (Y 0 ω : ℝ); P]).toNNReal
          ((j - n * P[fun ω ↦ (Y 0 ω : ℝ)]) / √(n : ℝ))| ≤ ε := by
  intro ε hε
  filter_upwards [TauCeti.Probability.localLimit_lattice_of_hasMaximalSpan Y hindep hident hspan
    ε hε] with n hn j ⟨i, hi⟩
  obtain rfl : j = n * c + d * i := by linarith
  simpa using hn i

/-- **The local limit theorem for first passage times at the scale `√n`.** Let `Y i` be independent
identically distributed integer random variables with `Y 0 ≥ -1` almost surely, whose law has
maximal span `d` on `c + dℤ`, and let `m` and `σ²` be the mean and the variance of `Y 0`. Let `τₖ`
be the first time at which the walk `k + Y 0 + ⋯` is at `0`, and `g` the density of `N(0, σ²)`. Then
for every `ε > 0`, for all large `n` and all `k : ℕ` with `d ∣ k + n c`,
`|(√n / d) · n · P(τₖ = n) - k · g((-k - n m) / √n)| ≤ ε k`. No moment is assumed: if `Y 0` is not
square integrable, then `σ² = 0` by the convention of `variance`, and `g = 0`. For maximal span one,
take `c = 0` and `d = 1`. -/
theorem localLimit_firstHit_gaussianPDFReal (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hstep : ∀ᵐ ω ∂P, -1 ≤ Y 0 ω)
    (hspan : (P.map (Y 0)).HasMaximalSpan c d) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (d : ℤ) ∣ k + n * c →
      |√(n : ℝ) / d * n * P.real {ω | (∀ s < n, 0 < (k : ℤ) + ∑ i ∈ range s, Y i ω) ∧
          (k : ℤ) + ∑ i ∈ range n, Y i ω = 0} -
        k * gaussianPDFReal 0 (Var[fun ω ↦ (Y 0 ω : ℝ); P]).toNNReal
          ((-k - n * P[fun ω ↦ (Y 0 ω : ℝ)]) / √(n : ℝ))| ≤ ε * k :=
  hindep.localLimit_firstHit_of_localLimit hident hstep
    (hindep.localLimit_of_hasMaximalSpan hident hspan)

/-- **First passage times of a centred left-continuous walk.** Let `Y i` be independent identically
distributed integer random variables with mean `0` and `Y 0 ≥ -1` almost surely, whose law has
maximal span `d` on `c + dℤ`, and let `τₖ` be the first time at which the walk `k + Y 0 + ⋯` is at
`0`. Then `n · √n · P(τₖ = n) → d k g(0)` along the `n` with `d ∣ k + n c`, where `g` is the density
of `N(0, σ²)` and `σ²` the variance of `Y 0`. No moment is assumed: if `Y 0` is not square
integrable, then `σ² = 0` by the convention of `variance`, `g = 0` and the limit is `0`; the
condition on the mean then holds also when `Y 0` is not integrable, by the convention of the
integral. The statement is vacuous if only finitely many `n` satisfy `d ∣ k + n c`. -/
theorem tendsto_mul_sqrt_mul_measureReal_firstHit (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hstep : ∀ᵐ ω ∂P, -1 ≤ Y 0 ω)
    (hspan : (P.map (Y 0)).HasMaximalSpan c d) (hmean : P[fun ω ↦ (Y 0 ω : ℝ)] = 0) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ n * √(n : ℝ) *
        P.real {ω | (∀ s < n, 0 < (k : ℤ) + ∑ i ∈ range s, Y i ω) ∧
          (k : ℤ) + ∑ i ∈ range n, Y i ω = 0})
      (atTop ⊓ 𝓟 {n | (d : ℤ) ∣ k + n * c})
      (𝓝 (d * k * gaussianPDFReal 0 (Var[fun ω ↦ (Y 0 ω : ℝ); P]).toNNReal 0)) := by
  have hloc := hindep.localLimit_of_hasMaximalSpan hident hspan
  simp only [hmean, mul_zero] at hloc
  simpa using hindep.tendsto_mul_measureReal_firstHit_of_localLimit hident hstep
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) (b := 0) (y := 0) (by simp)
    (TauCeti.Probability.contDiff_gaussianPDFReal 0 _ (n := 0)).continuous.continuousAt hloc k

end ProbabilityTheory.iIndepFun
