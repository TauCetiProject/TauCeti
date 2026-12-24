/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Convolution.Power
import Mathlib.Analysis.Subadditive

/-!
# The speed of a random walk

Let `μ` be a probability measure on a monoid `M`, the step law of the random walk that multiplies
its position on the right by independent steps of law `μ`. Started at the identity, its position
at time `n` has law the convolution power `μ^{*n} = μ.mconvolutionPower n`. A *length* is a
measurable function `ℓ : M → ℝ` with `ℓ ≥ 0` and `ℓ (x * y) ≤ ℓ x + ℓ y`, such as the word length
of a generating family of a group. The **speed** (rate of escape, drift) of the walk for `ℓ` is

`l(μ, ℓ) = inf_{n ≥ 1} E ℓ(X_n) / n = inf_{n ≥ 1} (∫ ℓ ∂μ^{*n}) / n`.

If `ℓ` is `μ`-integrable then, since `μ^{*(m+n)} = μ^{*m} ∗ₘ μ^{*n}`, the expected lengths
`E ℓ(X_n)` are finite and subadditive in `n`, so by Fekete's lemma `E ℓ(X_n) / n` converges to
`l(μ, ℓ)`, and `0 ≤ l(μ, ℓ) ≤ ∫ ℓ ∂μ`.

The subadditivity is proved for lower integrals of `[0, ∞]`-valued subadditive observables
first, where it needs no integrability, and transferred to Bochner integrals of lengths.

## Main definitions and results

* `MeasureTheory.Measure.lintegral_mconvolutionPower_add_le`,
  `MeasureTheory.Measure.lintegral_mconvolutionPower_le_mul`: for a measurable subadditive
  observable `f` in `[0, ∞]`, `n ↦ ∫⁻ f ∂μ^{*n}` is subadditive and at most `n * ∫⁻ f ∂μ`.
* `MeasureTheory.Measure.integrable_mconvolutionPower_of_le_add`: a `μ`-integrable length is
  integrable under every convolution power of `μ`.
* `MeasureTheory.Measure.integral_mconvolutionPower_add_le`,
  `MeasureTheory.Measure.integral_mconvolutionPower_le_mul`: the expected lengths are subadditive
  and `E ℓ(X_n) ≤ n * ∫ ℓ ∂μ`.
* `MeasureTheory.Measure.walkSpeed`: the speed `l(μ, ℓ) = ⨅ n, E ℓ(X_{n+1}) / (n + 1)`.
* `MeasureTheory.Measure.tendsto_integral_div_walkSpeed`: `E ℓ(X_n) / n → l(μ, ℓ)`.
* `MeasureTheory.Measure.walkSpeed_nonneg`, `MeasureTheory.Measure.walkSpeed_le_integral`:
  `0 ≤ l(μ, ℓ) ≤ ∫ ℓ ∂μ`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §14.1, p. 475, the paragraph before Theorem 14.9.
-/

public section

open Filter Topology
open scoped ENNReal

namespace MeasureTheory.Measure

variable {M : Type*} [Monoid M]

/-- A subadditive real function gives a subadditive observable in `[0, ∞]`. -/
private theorem ofReal_le_add {ℓ : M → ℝ} (hℓ : ∀ x y, ℓ (x * y) ≤ ℓ x + ℓ y) (x y : M) :
    ENNReal.ofReal (ℓ (x * y)) ≤ ENNReal.ofReal (ℓ x) + ENNReal.ofReal (ℓ y) :=
  (ENNReal.ofReal_le_ofReal (hℓ x y)).trans ENNReal.ofReal_add_le

variable [MeasurableSpace M]

section LIntegral

variable [MeasurableMul₂ M] (μ : Measure M) [IsProbabilityMeasure μ] {f : M → ℝ≥0∞}

/-- For a measurable subadditive observable `f` with values in `[0, ∞]`, the lower integrals
`∫⁻ f ∂μ^{*n}` against the convolution powers of a probability measure are subadditive in `n`. -/
theorem lintegral_mconvolutionPower_add_le (hf : Measurable f)
    (hfa : ∀ x y, f (x * y) ≤ f x + f y) (m n : ℕ) :
    ∫⁻ x, f x ∂μ.mconvolutionPower (m + n) ≤
      ∫⁻ x, f x ∂μ.mconvolutionPower m + ∫⁻ x, f x ∂μ.mconvolutionPower n := by
  rw [mconvolutionPower_add]
  refine (lintegral_mconv_le_of_le_add hf hfa).trans_eq ?_
  simp only [measure_univ, mul_one]

/-- For a measurable subadditive observable `f` with values in `[0, ∞]` and `n ≠ 0`, the lower
integral of `f` against the `n`-th convolution power of a probability measure `μ` is at most
`n * ∫⁻ f ∂μ`. -/
theorem lintegral_mconvolutionPower_le_mul (hf : Measurable f)
    (hfa : ∀ x y, f (x * y) ≤ f x + f y) {n : ℕ} (hn : n ≠ 0) :
    ∫⁻ x, f x ∂μ.mconvolutionPower n ≤ n * ∫⁻ x, f x ∂μ := by
  induction n with
  | zero => exact absurd rfl hn
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn'
    · simp
    · refine (lintegral_mconvolutionPower_add_le μ hf hfa n 1).trans ?_
      rw [mconvolutionPower_one, Nat.cast_succ, add_mul, one_mul]
      gcongr
      exact ih hn'

end LIntegral

section Integral

variable [MeasurableMul₂ M] {μ : Measure M} [IsProbabilityMeasure μ] {ℓ : M → ℝ}

/-- A measurable, nonnegative, subadditive length that is integrable for `μ` is integrable for
every convolution power of `μ`: the expected length of the walk at every time is finite. -/
theorem integrable_mconvolutionPower_of_le_add (hℓm : Measurable ℓ) (hℓ0 : ∀ x, 0 ≤ ℓ x)
    (hℓ : ∀ x y, ℓ (x * y) ≤ ℓ x + ℓ y) (hint : Integrable ℓ μ) (n : ℕ) :
    Integrable ℓ (μ.mconvolutionPower n) := by
  refine ⟨hℓm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hℓ0)]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [mconvolutionPower_zero, lintegral_dirac' _ hℓm.ennreal_ofReal]
    exact ENNReal.ofReal_lt_top
  · exact (lintegral_mconvolutionPower_le_mul μ hℓm.ennreal_ofReal (ofReal_le_add hℓ) hn).trans_lt
      (ENNReal.mul_lt_top (ENNReal.natCast_lt_top n) hint.lintegral_lt_top)

/-- **Subadditivity of the expected length.** For a measurable, nonnegative, subadditive length
`ℓ` integrable for the probability measure `μ`,
`∫ ℓ ∂μ^{*(m+n)} ≤ ∫ ℓ ∂μ^{*m} + ∫ ℓ ∂μ^{*n}`. -/
theorem integral_mconvolutionPower_add_le (hℓm : Measurable ℓ) (hℓ0 : ∀ x, 0 ≤ ℓ x)
    (hℓ : ∀ x y, ℓ (x * y) ≤ ℓ x + ℓ y) (hint : Integrable ℓ μ) (m n : ℕ) :
    ∫ x, ℓ x ∂μ.mconvolutionPower (m + n) ≤
      ∫ x, ℓ x ∂μ.mconvolutionPower m + ∫ x, ℓ x ∂μ.mconvolutionPower n := by
  have hfin (k : ℕ) :=
    (integrable_mconvolutionPower_of_le_add hℓm hℓ0 hℓ hint k).lintegral_lt_top.ne
  simp only [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hℓ0) hℓm.aestronglyMeasurable]
  rw [← ENNReal.toReal_add (hfin m) (hfin n)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin m, hfin n⟩)
    (lintegral_mconvolutionPower_add_le μ hℓm.ennreal_ofReal (ofReal_le_add hℓ) m n)

/-- For a measurable, nonnegative, subadditive length `ℓ` integrable for the probability measure
`μ` and `n ≠ 0`, the expected length at time `n` is at most `n * ∫ ℓ ∂μ`. -/
theorem integral_mconvolutionPower_le_mul (hℓm : Measurable ℓ) (hℓ0 : ∀ x, 0 ≤ ℓ x)
    (hℓ : ∀ x y, ℓ (x * y) ≤ ℓ x + ℓ y) (hint : Integrable ℓ μ) {n : ℕ} (hn : n ≠ 0) :
    ∫ x, ℓ x ∂μ.mconvolutionPower n ≤ n * ∫ x, ℓ x ∂μ := by
  have h1 := lintegral_mconvolutionPower_le_mul μ hℓm.ennreal_ofReal (ofReal_le_add hℓ) hn
  simp only [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hℓ0) hℓm.aestronglyMeasurable]
  rw [← ENNReal.toReal_natCast n, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hint.lintegral_lt_top.ne) h1

end Integral

/-- The **speed** `l(μ, ℓ) = inf_{n ≥ 1} (∫ ℓ ∂μ^{*n}) / n` of the random walk with step law `μ`
for a length `ℓ`, the expected value of `ℓ` at time `n` divided by `n`, minimized over `n ≥ 1`.
It is meant for a measurable, nonnegative, subadditive, `μ`-integrable `ℓ`, for which it is the
limit of `(∫ ℓ ∂μ^{*n}) / n` (`MeasureTheory.Measure.tendsto_integral_div_walkSpeed`); otherwise
the integrals may take the junk value `0` of a non-integrable function. -/
noncomputable def walkSpeed (μ : Measure M) (ℓ : M → ℝ) : ℝ :=
  ⨅ n : ℕ, (∫ x, ℓ x ∂μ.mconvolutionPower (n + 1)) / (n + 1)

theorem walkSpeed_def (μ : Measure M) (ℓ : M → ℝ) :
    μ.walkSpeed ℓ = ⨅ n : ℕ, (∫ x, ℓ x ∂μ.mconvolutionPower (n + 1)) / (n + 1) :=
  (rfl)

section Nonneg

variable {μ : Measure M} {ℓ : M → ℝ}

/-- For a nonnegative length the averaged expected lengths `(∫ ℓ ∂μ^{*n}) / n` are bounded
below. -/
private theorem bddBelow_range_integral_div (hℓ0 : ∀ x, 0 ≤ ℓ x) :
    BddBelow (Set.range fun n : ℕ ↦ (∫ x, ℓ x ∂μ.mconvolutionPower n) / n) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (integral_nonneg hℓ0) n.cast_nonneg⟩

/-- The speed for a nonnegative length is nonnegative. -/
theorem walkSpeed_nonneg (hℓ0 : ∀ x, 0 ≤ ℓ x) : 0 ≤ μ.walkSpeed ℓ :=
  le_ciInf fun _ ↦ div_nonneg (integral_nonneg hℓ0) (by positivity)

/-- For a nonnegative length, the speed is at most the expected length at every time `n ≠ 0`
divided by `n`. -/
theorem walkSpeed_le_div (hℓ0 : ∀ x, 0 ≤ ℓ x) {n : ℕ} (hn : n ≠ 0) :
    μ.walkSpeed ℓ ≤ (∫ x, ℓ x ∂μ.mconvolutionPower n) / n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [Nat.cast_succ]
  exact ciInf_le ⟨0, by rintro _ ⟨k, rfl⟩; exact div_nonneg (integral_nonneg hℓ0) (by positivity)⟩ m

/-- For a nonnegative length, the speed is at most the expected length of one step. -/
theorem walkSpeed_le_integral [MeasurableMul₂ M] [SFinite μ] (hℓ0 : ∀ x, 0 ≤ ℓ x) :
    μ.walkSpeed ℓ ≤ ∫ x, ℓ x ∂μ := by
  simpa only [mconvolutionPower_one, Nat.cast_one, div_one] using
    walkSpeed_le_div (μ := μ) hℓ0 one_ne_zero

/-- **The speed of a random walk is a limit.** For a probability measure `μ` and a measurable,
nonnegative, subadditive, `μ`-integrable length `ℓ`, the expected length at time `n` divided by
`n` converges to the speed: `(∫ ℓ ∂μ^{*n}) / n → l(μ, ℓ)`. -/
theorem tendsto_integral_div_walkSpeed [MeasurableMul₂ M] [IsProbabilityMeasure μ]
    (hℓm : Measurable ℓ) (hℓ0 : ∀ x, 0 ≤ ℓ x) (hℓ : ∀ x y, ℓ (x * y) ≤ ℓ x + ℓ y)
    (hint : Integrable ℓ μ) :
    Tendsto (fun n : ℕ ↦ (∫ x, ℓ x ∂μ.mconvolutionPower n) / n) atTop
      (𝓝 (μ.walkSpeed ℓ)) := by
  -- Fekete's lemma for the subadditive expected lengths; its limit is the infimum over `n ≥ 1`.
  have hu : Subadditive fun n ↦ ∫ x, ℓ x ∂μ.mconvolutionPower n :=
    integral_mconvolutionPower_add_le hℓm hℓ0 hℓ hint
  have hbdd := bddBelow_range_integral_div (μ := μ) hℓ0
  have hlim := hu.tendsto_lim hbdd
  suffices hu.lim = μ.walkSpeed ℓ by rwa [this] at hlim
  refine le_antisymm (le_ciInf fun n ↦ ?_) (ge_of_tendsto hlim ?_)
  · simpa only [Nat.cast_succ] using hu.lim_le_div hbdd n.succ_ne_zero
  · exact (eventually_ne_atTop 0).mono fun n hn ↦ walkSpeed_le_div hℓ0 hn

end Nonneg

end MeasureTheory.Measure
