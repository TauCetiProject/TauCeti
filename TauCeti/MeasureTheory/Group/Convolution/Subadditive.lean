/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Convolution.Power

/-!
# Subadditive observables under convolution powers

Let `μ` be a probability measure, or the zero measure, on a monoid `M` with measurable
multiplication. For a measurable
observable `f` with `f (x * y) ≤ f x + f y`, the identity `μ^{*(m+n)} = μ^{*m} ∗ₘ μ^{*n}` makes the
integrals `n ↦ ∫ f ∂μ^{*n}` subadditive. This is proved for lower integrals of `[0, ∞]`-valued
observables first, where it needs no integrability, and transferred to Bochner integrals of
nonnegative real-valued observables, such as the lengths used for the speed of a random walk.

## Main results

* `MeasureTheory.Measure.lintegral_mconvolutionPower_add_le`,
  `MeasureTheory.Measure.lintegral_mconvolutionPower_le_mul`: for a measurable subadditive
  observable `f` in `[0, ∞]`, `n ↦ ∫⁻ f ∂μ^{*n}` is subadditive and, for `n ≠ 0`, at most
  `n * ∫⁻ f ∂μ`.
* `MeasureTheory.Measure.integrable_mconvolutionPower_of_le_add`: for a finite measure `μ`, a
  `μ`-integrable, measurable, nonnegative, subadditive `ℓ : M → ℝ` is integrable under every
  convolution power of `μ`.
* `MeasureTheory.Measure.integral_mconvolutionPower_add_le`,
  `MeasureTheory.Measure.integral_mconvolutionPower_le_mul`: for such `ℓ`, `n ↦ ∫ ℓ ∂μ^{*n}` is
  subadditive and `∫ ℓ ∂μ^{*n} ≤ n * ∫ ℓ ∂μ` for `n ≠ 0`.

Each result has an additive counterpart for `MeasureTheory.Measure.convolutionPower` on an additive
monoid, such as `MeasureTheory.Measure.integral_convolutionPower_le_mul` for a norm on `ℝ^d`.
-/

public section

open scoped ENNReal

namespace MeasureTheory.Measure

variable {M : Type*} [Monoid M]

/-- A subadditive real function gives a subadditive observable in `[0, ∞]`. -/
@[to_additive ofReal_add_le_add
  /-- A subadditive real function on an additive monoid gives a subadditive observable in
  `[0, ∞]`. -/]
private theorem ofReal_le_add {ℓ : M → ℝ} (hℓ : ∀ x y, ℓ (x * y) ≤ ℓ x + ℓ y) (x y : M) :
    ENNReal.ofReal (ℓ (x * y)) ≤ ENNReal.ofReal (ℓ x) + ENNReal.ofReal (ℓ y) :=
  (ENNReal.ofReal_le_ofReal (hℓ x y)).trans ENNReal.ofReal_add_le

variable [MeasurableSpace M]

/-- The convolution powers of a probability measure or the zero measure have total mass at
most `1`. -/
@[to_additive convolutionPower_univ_le_one
  /-- The additive convolution powers of a probability measure or the zero measure have total
  mass at most `1`. -/]
private theorem mconvolutionPower_univ_le_one (μ : Measure M) [IsZeroOrProbabilityMeasure μ]
    (n : ℕ) : μ.mconvolutionPower n Set.univ ≤ 1 := by
  obtain rfl | _ := eq_zero_or_isProbabilityMeasure μ
  · cases n <;> simp
  · exact prob_le_one

section LIntegral

variable [MeasurableMul₂ M] (μ : Measure M) [IsZeroOrProbabilityMeasure μ] {f : M → ℝ≥0∞}

/-- For a measurable subadditive observable `f` with values in `[0, ∞]`, the lower integrals
`∫⁻ f ∂μ^{*n}` against the convolution powers of a probability measure or the zero measure are
subadditive in `n`. -/
@[to_additive lintegral_convolutionPower_add_le
  /-- For a measurable observable `f` with values in `[0, ∞]` and `f (x + y) ≤ f x + f y`, the lower
  integrals `∫⁻ f ∂μ^{*n}` against the additive convolution powers of a probability measure or the
  zero measure are subadditive in `n`. -/]
theorem lintegral_mconvolutionPower_add_le (hf : Measurable f)
    (hfa : ∀ x y, f (x * y) ≤ f x + f y) (m n : ℕ) :
    ∫⁻ x, f x ∂μ.mconvolutionPower (m + n) ≤
      ∫⁻ x, f x ∂μ.mconvolutionPower m + ∫⁻ x, f x ∂μ.mconvolutionPower n := by
  rw [mconvolutionPower_add]
  refine (lintegral_mconv_le_of_le_add hf hfa).trans (add_le_add ?_ ?_) <;>
    exact mul_le_of_le_one_right zero_le (mconvolutionPower_univ_le_one μ _)

/-- For a measurable subadditive observable `f` with values in `[0, ∞]` and `n ≠ 0`, the lower
integral of `f` against the `n`-th convolution power of a probability measure or the zero measure
`μ` is at most `n * ∫⁻ f ∂μ`. -/
@[to_additive lintegral_convolutionPower_le_mul
  /-- For a measurable observable `f` with values in `[0, ∞]`, `f (x + y) ≤ f x + f y` and `n ≠ 0`,
  the lower integral of `f` against the `n`-th additive convolution power of a probability measure
  or the zero measure `μ` is at most `n * ∫⁻ f ∂μ`. -/]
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

variable [MeasurableMul₂ M] {μ : Measure M} {ℓ : M → ℝ}

/-- For a finite measure `μ`, a measurable, nonnegative, subadditive length that is integrable for
`μ` is integrable for every convolution power of `μ`: the expected length of the walk at every
time is finite. -/
@[to_additive integrable_convolutionPower_of_le_add
  /-- For a finite measure `μ`, a measurable, nonnegative length with `ℓ (x + y) ≤ ℓ x + ℓ y` that
  is integrable for `μ` is integrable for every additive convolution power of `μ`. -/]
theorem integrable_mconvolutionPower_of_le_add [IsFiniteMeasure μ] (hℓm : Measurable ℓ)
    (hℓ0 : ∀ x, 0 ≤ ℓ x) (hℓ : ∀ x y, ℓ (x * y) ≤ ℓ x + ℓ y) (hint : Integrable ℓ μ) (n : ℕ) :
    Integrable ℓ (μ.mconvolutionPower n) := by
  refine ⟨hℓm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hℓ0)]
  induction n with
  | zero =>
    rw [mconvolutionPower_zero, lintegral_dirac' _ hℓm.ennreal_ofReal]
    exact ENNReal.ofReal_lt_top
  | succ n ih =>
    rw [mconvolutionPower_succ]
    refine (lintegral_mconv_le_of_le_add hℓm.ennreal_ofReal (ofReal_le_add hℓ)).trans_lt ?_
    exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ih (measure_lt_top _ _),
      ENNReal.mul_lt_top hint.lintegral_lt_top (measure_lt_top _ _)⟩

variable [IsZeroOrProbabilityMeasure μ]

/-- **Subadditivity of the expected length.** For a measurable, nonnegative, subadditive length
`ℓ` integrable for the probability measure or zero measure `μ`,
`∫ ℓ ∂μ^{*(m+n)} ≤ ∫ ℓ ∂μ^{*m} + ∫ ℓ ∂μ^{*n}`. -/
@[to_additive integral_convolutionPower_add_le
  /-- For a measurable, nonnegative length `ℓ` with `ℓ (x + y) ≤ ℓ x + ℓ y`, integrable for the
  probability measure or zero measure `μ`, the integrals of `ℓ` against the additive convolution
  powers of `μ` satisfy `∫ ℓ ∂μ^{*(m+n)} ≤ ∫ ℓ ∂μ^{*m} + ∫ ℓ ∂μ^{*n}`. -/]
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
or zero measure `μ` and `n ≠ 0`, the expected length at time `n` is at most `n * ∫ ℓ ∂μ`. -/
@[to_additive integral_convolutionPower_le_mul
  /-- For a measurable, nonnegative length `ℓ` with `ℓ (x + y) ≤ ℓ x + ℓ y`, integrable for the
  probability measure or zero measure `μ`, and `n ≠ 0`, the integral of `ℓ` against the `n`-th
  additive convolution power of `μ` is at most `n * ∫ ℓ ∂μ`. -/]
theorem integral_mconvolutionPower_le_mul (hℓm : Measurable ℓ) (hℓ0 : ∀ x, 0 ≤ ℓ x)
    (hℓ : ∀ x y, ℓ (x * y) ≤ ℓ x + ℓ y) (hint : Integrable ℓ μ) {n : ℕ} (hn : n ≠ 0) :
    ∫ x, ℓ x ∂μ.mconvolutionPower n ≤ n * ∫ x, ℓ x ∂μ := by
  have h1 := lintegral_mconvolutionPower_le_mul μ hℓm.ennreal_ofReal (ofReal_le_add hℓ) hn
  simp only [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hℓ0) hℓm.aestronglyMeasurable]
  rw [← ENNReal.toReal_natCast n, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hint.lintegral_lt_top.ne) h1

end Integral

end MeasureTheory.Measure
