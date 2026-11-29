/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Translation
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Gaussian.NullSets

/-!
# The Gaussian shift inequality

Write `γ = stdGaussian E` on a finite-dimensional real inner product space `E` and
`Φ = cdf (gaussianReal 0 1)`. Among functions `g : E → [0, 1]` with a given Gaussian mean, a
half-space indicator loses the most mean under a translation `z ↦ z + δ`:

* if `Φ t ≤ ∫ g dγ`, then `Φ (t - ‖δ‖) ≤ ∫ g (z + δ) dγ(z)`;
* if `∫ g dγ ≤ Φ t`, then `∫ g (z + δ) dγ(z) ≤ Φ (t + ‖δ‖)`.

Both bounds are attained, for `δ ≠ 0` and `u = ‖δ‖⁻¹ • δ`, by the indicators of the half-spaces
`{z | ⟪z, u⟫ ≤ t}` and `{z | -t ≤ ⟪z, u⟫}`, which have mean `Φ t`.

These are the bounds through which Gaussian smoothing controls how fast a smoothed probability
can change: applied to `z ↦ f (x + σ z)` with shift `δ / σ`, they bound the smoothing of `f` at
`x + δ` in terms of its value at `x`, which gives the Lipschitz property of the smoothed probit
and the certified radius of a smoothed classifier.

The lower bound compares `g` with the half-space indicator `h` through the Cameron–Martin
density `r z = exp (⟪z, δ⟫ - ‖δ‖² / 2)` of the translate of `γ`: with
`c = exp (t ‖δ‖ - ‖δ‖² / 2)`, the product `(g - h) (r - c)` is pointwise nonnegative. The upper
bound is the lower bound for `1 - g`.

## Main results

* `TauCeti.Probability.RandomizedSmoothing.cdf_gaussianReal_sub_norm_le_integral_add`: the lower
  form.
* `TauCeti.Probability.RandomizedSmoothing.integral_add_le_cdf_gaussianReal_add_norm`: the upper
  form.
* `TauCeti.Probability.RandomizedSmoothing.integral_indicator_setOf_inner_le_add_self` and
  `TauCeti.Probability.RandomizedSmoothing.integral_indicator_setOf_le_inner_add_self`: the
  translated means of the extremal half-space indicators.

## References

* J. Cohen, E. Rosenfeld and J. Z. Kolter, *Certified adversarial robustness via randomized
  smoothing*, ICML 2019, arXiv:1902.02918, Lemma 4.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace

namespace TauCeti.Probability.RandomizedSmoothing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Translated by `δ`, the indicator of the half-space `{x | ⟪x, ‖δ‖⁻¹ • δ⟫ ≤ t}` has standard
Gaussian mean `Φ (t - ‖δ‖)`. Its own mean is `Φ t`
(`TauCeti.Probability.measureReal_stdGaussian_setOf_inner_le`), so it attains the lower form of
the Gaussian shift inequality. -/
theorem integral_indicator_setOf_inner_le_add_self {δ : E} (hδ : δ ≠ 0) (t : ℝ) :
    ∫ z, {x : E | ⟪x, ‖δ‖⁻¹ • δ⟫ ≤ t}.indicator 1 (z + δ) ∂stdGaussian E =
      cdf (gaussianReal 0 1) (t - ‖δ‖) := by
  have h : (fun z => {x : E | ⟪x, ‖δ‖⁻¹ • δ⟫ ≤ t}.indicator (1 : E → ℝ) (z + δ)) =
      {z : E | ⟪z + δ, ‖δ‖⁻¹ • δ⟫ ≤ t}.indicator 1 := by
    ext z
    simp [indicator_apply]
  rw [h, integral_indicator_one (measurableSet_le (by fun_prop) measurable_const),
    measureReal_stdGaussian_setOf_inner_add_le (by simpa using norm_smul_inv_norm (𝕜 := ℝ) hδ),
    (by simp [real_inner_smul_right, sq, hδ] : ⟪δ, ‖δ‖⁻¹ • δ⟫ = ‖δ‖)]

/-- Translated by `δ`, the indicator of the half-space `{x | -t ≤ ⟪x, ‖δ‖⁻¹ • δ⟫}` has standard
Gaussian mean `Φ (t + ‖δ‖)`. Its own mean is `Φ t`, so it attains the upper form of the Gaussian
shift inequality. -/
theorem integral_indicator_setOf_le_inner_add_self {δ : E} (hδ : δ ≠ 0) (t : ℝ) :
    ∫ z, {x : E | -t ≤ ⟪x, ‖δ‖⁻¹ • δ⟫}.indicator 1 (z + δ) ∂stdGaussian E =
      cdf (gaussianReal 0 1) (t + ‖δ‖) := by
  have h : (fun z => {x : E | -t ≤ ⟪x, ‖δ‖⁻¹ • δ⟫}.indicator (1 : E → ℝ) (z + δ)) =
      {z : E | ⟪z + δ, -(‖δ‖⁻¹ • δ)⟫ ≤ t}.indicator 1 := by
    ext z
    simp [indicator_apply, inner_neg_right, neg_le]
  rw [h, integral_indicator_one (measurableSet_le (by fun_prop) measurable_const),
    measureReal_stdGaussian_setOf_inner_add_le
      (by simpa using norm_smul_inv_norm (𝕜 := ℝ) hδ),
    inner_neg_right, (by simp [real_inner_smul_right, sq, hδ] : ⟪δ, ‖δ‖⁻¹ • δ⟫ = ‖δ‖),
    sub_neg_eq_add]

/-- The pointwise comparison behind the Gaussian shift inequality. For `g ∈ [0, 1]` and the
value `h` at a point of coordinate `a` of the indicator of the half-space of coordinates at most
`t`, the difference `g - h` and the difference of the Cameron–Martin density
`exp (s a - s² / 2)` from its boundary value `exp (t s - s² / 2)` have the same sign. -/
private theorem exp_mul_sub_le_exp_mul_sub {s g h a t : ℝ} (hs : 0 ≤ s) (hg0 : 0 ≤ g)
    (hg1 : g ≤ 1) (hh : h = if a ≤ t then 1 else 0) :
    exp (t * s - s ^ 2 / 2) * (g - h) ≤
      exp (s * a - s ^ 2 / 2) * g - exp (s * a - s ^ 2 / 2) * h := by
  have hkey : 0 ≤ (g - h) * (exp (s * a - s ^ 2 / 2) - exp (t * s - s ^ 2 / 2)) := by
    by_cases hat : a ≤ t
    · -- On the half-space both factors are nonpositive.
      have hexp := exp_le_exp.2 (show s * a - s ^ 2 / 2 ≤ t * s - s ^ 2 / 2 by nlinarith)
      simp only [hh, hat, ↓reduceIte]
      nlinarith
    · -- Off the half-space both factors are nonnegative.
      have hexp := exp_le_exp.2
        (show t * s - s ^ 2 / 2 ≤ s * a - s ^ 2 / 2 by nlinarith [(not_le.1 hat).le])
      simp only [hh, hat, ↓reduceIte]
      nlinarith
  nlinarith

/-- **The Gaussian shift inequality, lower form.** If a function `g : E → [0, 1]` has standard
Gaussian mean at least `Φ t`, then its translate by `δ` has mean at least `Φ (t - ‖δ‖)`. No
measurability of `g` is needed: without it the mean of `g` is zero, below `Φ t`. -/
theorem cdf_gaussianReal_sub_norm_le_integral_add {g : E → ℝ}
    (h0 : ∀ z, 0 ≤ g z) (h1 : ∀ z, g z ≤ 1) {t : ℝ}
    (ht : cdf (gaussianReal 0 1) t ≤ ∫ z, g z ∂stdGaussian E) (δ : E) :
    cdf (gaussianReal 0 1) (t - ‖δ‖) ≤ ∫ z, g (z + δ) ∂stdGaussian E := by
  by_cases hg : AEStronglyMeasurable g (stdGaussian E)
  swap
  · rw [integral_undef fun hi => hg hi.1] at ht
    exact absurd ht (not_le.2 (cdf_gaussianReal_pos 0 one_ne_zero t))
  rcases eq_or_ne δ 0 with rfl | hδ
  · simpa using ht
  -- Compare `g` with the extremal half-space indicator `h` in the direction `u` of `δ`, through
  -- the Cameron–Martin density `r` of the translate and its value `c` on the boundary of `H`.
  set s := ‖δ‖
  set u : E := s⁻¹ • δ
  have hzδ : ∀ z, ⟪z, δ⟫ = s * ⟪z, u⟫ := fun z => by
    rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 hδ), one_mul]
  set H := {x : E | ⟪x, u⟫ ≤ t}
  have hH : MeasurableSet H := measurableSet_le (by fun_prop) measurable_const
  set h : E → ℝ := H.indicator 1
  set r : E → ℝ := fun z => exp (⟪z, δ⟫ - s ^ 2 / 2)
  set c : ℝ := exp (t * s - s ^ 2 / 2)
  have hg1 : ∀ z, ‖g z‖ ≤ 1 := fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 z)]
    exact h1 z
  have hh1 : ∀ z, ‖h z‖ ≤ 1 := fun z => norm_indicator_le_norm_self _ z |>.trans_eq (by simp)
  have hgi : Integrable g (stdGaussian E) :=
    .of_bound hg 1 (.of_forall hg1)
  have hhi : Integrable h (stdGaussian E) := (integrable_const (1 : ℝ)).indicator hH
  have hr := integrable_exp_inner_sub_stdGaussian δ
  have hrg : Integrable (fun z => r z * g z) (stdGaussian E) :=
    hr.mul_bdd hg (.of_forall hg1)
  have hrh : Integrable (fun z => r z * h z) (stdGaussian E) :=
    hr.mul_bdd hhi.aestronglyMeasurable (.of_forall hh1)
  have hpt : ∀ z, c * (g z - h z) ≤ r z * g z - r z * h z := fun z => by
    simpa only [r, hzδ] using exp_mul_sub_le_exp_mul_sub (norm_nonneg δ) (h0 z) (h1 z)
      (h := h z) (a := ⟪z, u⟫) (by simp [h, H, indicator_apply])
  have hmono : ∫ z, c * (g z - h z) ∂stdGaussian E ≤
      ∫ z, (r z * g z - r z * h z) ∂stdGaussian E :=
    integral_mono ((hgi.sub hhi).const_mul c) (hrg.sub hrh) hpt
  -- Integrate: the weighted means are the translated means, by the Cameron–Martin formula.
  have hgδ : ∫ z, g (z + δ) ∂stdGaussian E = ∫ z, r z * g z ∂stdGaussian E :=
    integral_add_right_stdGaussian g δ
  have hhδ : ∫ z, r z * h z ∂stdGaussian E = cdf (gaussianReal 0 1) (t - s) :=
    (integral_add_right_stdGaussian h δ).symm.trans
      (integral_indicator_setOf_inner_le_add_self hδ t)
  have hmean : ∫ z, h z ∂stdGaussian E = cdf (gaussianReal 0 1) t := by
    rw [integral_indicator_one hH,
      measureReal_stdGaussian_setOf_inner_le (by simpa using norm_smul_inv_norm (𝕜 := ℝ) hδ)]
  rw [integral_const_mul, integral_sub hgi hhi, integral_sub hrg hrh, hhδ, ← hgδ,
    hmean] at hmono
  nlinarith [exp_nonneg (t * s - s ^ 2 / 2)]

/-- **The Gaussian shift inequality, upper form.** If a function `g : E → [0, 1]` has standard
Gaussian mean at most `Φ t`, then its translate by `δ` has mean at most `Φ (t + ‖δ‖)`. No
measurability of `g` is needed. -/
theorem integral_add_le_cdf_gaussianReal_add_norm {g : E → ℝ}
    (h0 : ∀ z, 0 ≤ g z) (h1 : ∀ z, g z ≤ 1) {t : ℝ}
    (ht : ∫ z, g z ∂stdGaussian E ≤ cdf (gaussianReal 0 1) t) (δ : E) :
    ∫ z, g (z + δ) ∂stdGaussian E ≤ cdf (gaussianReal 0 1) (t + ‖δ‖) := by
  -- Translations preserve Gaussian null sets, so `g` and its translate are almost everywhere
  -- strongly measurable together; otherwise the translated mean is zero.
  have hqmp : ∀ y : E, QuasiMeasurePreserving (· + y) (stdGaussian E) (stdGaussian E) :=
    fun y => by simpa [add_comm] using quasiMeasurePreserving_add_smul_stdGaussian y one_ne_zero
  by_cases hg : AEStronglyMeasurable g (stdGaussian E)
  swap
  · have hgδ : ¬ AEStronglyMeasurable (fun z => g (z + δ)) (stdGaussian E) := fun h =>
      hg (by simpa [Function.comp_def] using h.comp_quasiMeasurePreserving (hqmp (-δ)))
    rw [integral_undef fun hi => hgδ hi.1]
    exact cdf_nonneg _ _
  -- Otherwise apply the lower form to the complementary function `1 - g` at `-t`.
  have hg1 : ∀ z, ‖g z‖ ≤ 1 := fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 z)]
    exact h1 z
  have hcompl : ∀ k : E → ℝ, AEStronglyMeasurable k (stdGaussian E) → (∀ z, ‖k z‖ ≤ 1) →
      ∫ z, (1 - k z) ∂stdGaussian E = 1 - ∫ z, k z ∂stdGaussian E := fun k hk hk1 => by
    rw [integral_sub (integrable_const 1) (.of_bound hk 1 (.of_forall hk1))]
    simp
  have hlow := cdf_gaussianReal_sub_norm_le_integral_add (g := fun z => 1 - g z)
    (fun z => sub_nonneg.2 (h1 z)) (fun z => by linarith [h0 z])
    (t := -t) (by rw [hcompl g hg hg1, cdf_gaussianReal_zero_one_neg]; linarith) δ
  rw [hcompl (fun z => g (z + δ)) (hg.comp_quasiMeasurePreserving (hqmp δ)) (fun z => hg1 _),
    ← neg_add', cdf_gaussianReal_zero_one_neg] at hlow
  linarith

end TauCeti.Probability.RandomizedSmoothing
