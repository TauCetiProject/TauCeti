/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Convolution.Power
import TauCeti.MeasureTheory.Group.Convolution.Integrable
import Mathlib.MeasureTheory.Group.IntegralConvolution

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
* `MeasureTheory.Measure.integral_mconvolutionPower_add_le`,
  `MeasureTheory.Measure.integral_mconvolutionPower_le_mul`: for a `μ`-integrable, measurable,
  nonnegative, subadditive `ℓ : M → ℝ`, `n ↦ ∫ ℓ ∂μ^{*n}` is subadditive and
  `∫ ℓ ∂μ^{*n} ≤ n * ∫ ℓ ∂μ` for `n ≠ 0`.
* `MeasureTheory.Measure.integral_mconvolutionPower_eq_mul`: for a `μ`-integrable, measurable
  additive `φ : M → ℝ`, `φ (x * y) = φ x + φ y`, the integral is `∫ φ ∂μ^{*n} = n * ∫ φ ∂μ`.

The integrability of such `ℓ` under every convolution power is
`MeasureTheory.Measure.integrable_mconvolutionPower_of_le_add`, in
`TauCeti.MeasureTheory.Group.Convolution.Integrable`.

Each result has an additive counterpart for `MeasureTheory.Measure.convolutionPower` on an additive
monoid, such as `MeasureTheory.Measure.integral_convolutionPower_le_mul` for a norm on `ℝ^d`.
For the powers `‖·‖ ^ p` of a norm with `0 < p ≤ 1` this gives
`MeasureTheory.Measure.integral_norm_rpow_convolutionPower_le_of_le_one`, in
`TauCeti.Probability.Moments.ConvolutionPower`.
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
    exact mul_le_of_le_one_right zero_le prob_le_one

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
  simpa using Finset.le_sum_nonempty_of_subadditive
    (fun k : ℕ ↦ ∫⁻ x, f x ∂μ.mconvolutionPower k)
    (lintegral_mconvolutionPower_add_le μ hf hfa) (Finset.nonempty_range_iff.2 hn) (fun _ ↦ 1)

end LIntegral

section Integral

variable [MeasurableMul₂ M] {μ : Measure M} [IsZeroOrProbabilityMeasure μ] {ℓ : M → ℝ}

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
  simpa using Finset.le_sum_nonempty_of_subadditive
    (fun k : ℕ ↦ ∫ x, ℓ x ∂μ.mconvolutionPower k)
    (integral_mconvolutionPower_add_le hℓm hℓ0 hℓ hint) (Finset.nonempty_range_iff.2 hn)
    (fun _ ↦ 1)

/-- For a measurable additive function `φ`, that is, `φ (x * y) = φ x + φ y`, integrable for the
probability measure or zero measure `μ`, the integral of `φ` against the `n`-th convolution power
of `μ` is `n * ∫ φ ∂μ`. The counterpart on an additive monoid is
`MeasureTheory.Measure.integral_addMonoidHom_convolutionPower`. -/
theorem integral_mconvolutionPower_eq_mul {φ : M → ℝ} (hφm : Measurable φ)
    (hφ : ∀ x y, φ (x * y) = φ x + φ y) (hint : Integrable φ μ) (n : ℕ) :
    ∫ x, φ x ∂μ.mconvolutionPower n = n * ∫ x, φ x ∂μ := by
  have hpow (k : ℕ) : Integrable φ (μ.mconvolutionPower k) := by
    refine (integrable_norm_iff hφm.aestronglyMeasurable).1 ?_
    exact integrable_mconvolutionPower_of_le_add hφm.norm (fun _ ↦ norm_nonneg _)
      (fun x y ↦ hφ x y ▸ norm_add_le _ _) hint.norm k
  induction n with
  | zero =>
    have h1 : φ 1 = 0 := by simpa using hφ 1 1
    simp [integral_dirac' _ _ hφm.stronglyMeasurable, h1]
  | succ n ih =>
    rcases eq_zero_or_isProbabilityMeasure μ with rfl | _
    · simp [mconvolutionPower_succ]
    have h := hpow (n + 1)
    rw [mconvolutionPower_succ] at h ⊢
    have hinner (x : M) : ∫ y, φ (x * y) ∂μ = φ x + ∫ y, φ y ∂μ := by
      simp_rw [hφ]
      simp [integral_add (integrable_const _) hint]
    simp_rw [integral_mconv h, hinner]
    rw [integral_add (hpow n) (integrable_const _), ih]
    simp [add_mul]

end Integral

end MeasureTheory.Measure
