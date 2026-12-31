/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Convolution.Power

/-!
# Submultiplicative functions under convolutions

Let `f ≥ 0` be a measurable real function on a monoid with `f (x * y) ≤ K * f x * f y` for a
constant `K`, such as `x ↦ exp (c * |x|)` with `c ≥ 0` or `x ↦ max 1 (|x| ^ p)` with `p ≥ 0` on the
additive group `ℝ`. If `f` is integrable for `μ` and for `ν`, it is integrable for `μ ∗ₘ ν`, and
hence for every convolution power of `μ`, with `∫ f ∂μ^{*(n+1)} ≤ K ^ n * (∫ f ∂μ) ^ (n + 1)`. If
`μ` and `ν` are s-finite, `∫ f ∂(μ ∗ₘ ν) ≤ K * ∫ f ∂μ * ∫ f ∂ν`. In a group the converse holds as
well: a convolution of two nonzero s-finite measures integrates `f` only if both factors do, since
`f y ≤ K * f x⁻¹ * f (x * y)`.

In probabilistic terms, for independent `X` and `Y` with values in a group, `f (X * Y)` is
integrable if and only if `f X` and `f Y` are.

## Main results

* `MeasureTheory.Measure.integrable_mconv_iff_of_le_mul`: on a group, `f` is integrable for a
  convolution of nonzero s-finite measures if and only if it is integrable for both factors.
* `MeasureTheory.Measure.integral_mconv_le_of_le_mul`: `∫ f ∂(μ ∗ₘ ν) ≤ K * ∫ f ∂μ * ∫ f ∂ν`.
* `MeasureTheory.Measure.integrable_mconvolutionPower_of_le_mul`,
  `MeasureTheory.Measure.integral_mconvolutionPower_succ_le_of_le_mul`: the same for convolution
  powers.

Each result has an additive counterpart, such as
`MeasureTheory.Measure.integrable_conv_iff_of_le_mul`.

If `ℓ ≥ 0` is subadditive, then `1 + ℓ` is submultiplicative with `K = 1`. In this way
`MeasureTheory.Measure.integrable_mconvolutionPower_of_le_add`, the corresponding result for
subadditive functions and finite measures, is deduced from
`MeasureTheory.Measure.integrable_mconvolutionPower_of_le_mul`.

## References

* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in
  Advanced Mathematics 68, Cambridge University Press, 1999, §25.
-/

public section

namespace MeasureTheory.Measure

section Monoid

variable {M : Type*} [Monoid M] [MeasurableSpace M] [MeasurableMul₂ M] {μ ν : Measure M}
  {f : M → ℝ} {K : ℝ}

/-- A measurable `f ≥ 0` with `f (x * y) ≤ K * f x * f y` that is integrable for `μ` and `ν` is
integrable for `μ ∗ₘ ν`. -/
@[to_additive integrable_conv_of_le_mul
  /-- A measurable `f ≥ 0` with `f (x + y) ≤ K * f x * f y` that is integrable for `μ` and `ν` is
  integrable for `μ ∗ ν`. -/]
theorem integrable_mconv_of_le_mul (hfm : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hf : ∀ x y, f (x * y) ≤ K * f x * f y) (hμ : Integrable f μ) (hν : Integrable f ν) :
    Integrable f (μ ∗ₘ ν) := by
  rw [Measure.mconv, integrable_map_measure hfm.aestronglyMeasurable (by fun_prop)]
  refine ((hμ.const_mul K).mul_prod hν).mono'
    (hfm.comp measurable_mul).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  simpa [abs_of_nonneg (hf0 _)] using hf p.1 p.2

/-- For a measurable `f ≥ 0` with `f (x * y) ≤ K * f x * f y` that is integrable for `μ` and `ν`,
`∫ f ∂(μ ∗ₘ ν) ≤ K * ∫ f ∂μ * ∫ f ∂ν`. -/
@[to_additive integral_conv_le_of_le_mul
  /-- For a measurable `f ≥ 0` with `f (x + y) ≤ K * f x * f y` that is integrable for `μ` and `ν`,
  `∫ f ∂(μ ∗ ν) ≤ K * ∫ f ∂μ * ∫ f ∂ν`. -/]
theorem integral_mconv_le_of_le_mul [SFinite μ] [SFinite ν] (hfm : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hf : ∀ x y, f (x * y) ≤ K * f x * f y) (hμ : Integrable f μ)
    (hν : Integrable f ν) :
    ∫ x, f x ∂(μ ∗ₘ ν) ≤ K * (∫ x, f x ∂μ) * ∫ x, f x ∂ν := by
  rw [Measure.mconv, integral_map (by fun_prop) hfm.aestronglyMeasurable,
    ← integral_const_mul K f, ← integral_prod_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ ↦ hf0 _) ((hμ.const_mul K).mul_prod hν)
    (ae_of_all _ fun p ↦ hf p.1 p.2)

/-- A measurable `f ≥ 0` with `f (x * y) ≤ K * f x * f y` that is integrable for `μ` is integrable
for every convolution power of `μ`. -/
@[to_additive integrable_convolutionPower_of_le_mul
  /-- A measurable `f ≥ 0` with `f (x + y) ≤ K * f x * f y` that is integrable for `μ` is integrable
  for every convolution power of `μ`. -/]
theorem integrable_mconvolutionPower_of_le_mul (hfm : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hf : ∀ x y, f (x * y) ≤ K * f x * f y) (hμ : Integrable f μ) (n : ℕ) :
    Integrable f (μ.mconvolutionPower n) := by
  induction n with
  | zero => exact mconvolutionPower_zero μ ▸ integrable_dirac' hfm.stronglyMeasurable (by simp)
  | succ n ih =>
    rw [mconvolutionPower_succ]
    exact integrable_mconv_of_le_mul hfm hf0 hf ih hμ

/-- For a measurable `f ≥ 0` with `f (x * y) ≤ K * f x * f y` that is integrable for `μ`,
`∫ f ∂μ^{*(n+1)} ≤ K ^ n * (∫ f ∂μ) ^ (n + 1)`. -/
@[to_additive integral_convolutionPower_succ_le_of_le_mul
  /-- For a measurable `f ≥ 0` with `f (x + y) ≤ K * f x * f y` that is integrable for `μ`,
  `∫ f ∂μ^{*(n+1)} ≤ K ^ n * (∫ f ∂μ) ^ (n + 1)`. -/]
theorem integral_mconvolutionPower_succ_le_of_le_mul (hfm : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hf : ∀ x y, f (x * y) ≤ K * f x * f y) (hμ : Integrable f μ) (n : ℕ) :
    ∫ x, f x ∂μ.mconvolutionPower (n + 1) ≤ K ^ n * (∫ x, f x ∂μ) ^ (n + 1) := by
  rcases lt_or_ge K 0 with hK | hK
  · -- For `K < 0` the hypotheses force `f = 0`.
    have h0 (x : M) : f x = 0 := (hf0 x).antisymm' <| by
      simpa using (hf x 1).trans (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hK.le (hf0 x)) (hf0 1))
    simp [h0]
  have hI : 0 ≤ ∫ x, f x ∂μ := integral_nonneg hf0
  by_cases hsf : SFinite μ
  swap
  · -- The powers of a measure that is not s-finite vanish.
    rw [mconvolutionPower_succ_of_not_sfinite hsf, integral_zero_measure]
    positivity
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mconvolutionPower_succ]
    refine (integral_mconv_le_of_le_mul hfm hf0 hf
      (integrable_mconvolutionPower_of_le_mul hfm hf0 hf hμ (n + 1)) hμ).trans ?_
    calc K * (∫ x, f x ∂μ.mconvolutionPower (n + 1)) * ∫ x, f x ∂μ
        ≤ K * (K ^ n * (∫ x, f x ∂μ) ^ (n + 1)) * ∫ x, f x ∂μ := by gcongr
      _ = K ^ (n + 1) * (∫ x, f x ∂μ) ^ (n + 1 + 1) := by ring

end Monoid

section Group

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] {μ ν : Measure G}
  {f : G → ℝ} {K : ℝ}

/-- **Submultiplicative moments of a convolution.** Let `f ≥ 0` be measurable on a group with
`f (x * y) ≤ K * f x * f y`. A convolution of two nonzero s-finite measures integrates `f` if and
only if both factors do. -/
@[to_additive integrable_conv_iff_of_le_mul
  /-- **Submultiplicative moments of a convolution.** Let `f ≥ 0` be measurable on an additive group
  with `f (x + y) ≤ K * f x * f y`. A convolution of two nonzero s-finite measures integrates `f` if
  and only if both factors do. -/]
theorem integrable_mconv_iff_of_le_mul [SFinite μ] [SFinite ν] [NeZero μ] [NeZero ν]
    (hfm : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hf : ∀ x y, f (x * y) ≤ K * f x * f y) :
    Integrable f (μ ∗ₘ ν) ↔ Integrable f μ ∧ Integrable f ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ integrable_mconv_of_le_mul hfm hf0 hf h.1 h.2⟩
  rw [Measure.mconv, integrable_map_measure hfm.aestronglyMeasurable (by fun_prop)] at h
  obtain ⟨y, hy⟩ := h.prod_left_ae.exists
  obtain ⟨x, hx⟩ := h.prod_right_ae.exists
  constructor
  · refine (hy.const_mul (K * f y⁻¹)).mono' hfm.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (hf0 z), Function.comp_apply, mul_right_comm]
    simpa using hf (z * y) y⁻¹
  · refine (hx.const_mul (K * f x⁻¹)).mono' hfm.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (hf0 z), Function.comp_apply]
    simpa using hf x⁻¹ (x * z)

end Group

end MeasureTheory.Measure
