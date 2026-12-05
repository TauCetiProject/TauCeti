/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.NullSets
public import TauCeti.Probability.Distributions.Gaussian.OrthogonalSplitting

import TauCeti.Algebra.Order.Ring.Basic

/-!
# The Gaussian shift inequality

Write `γ = stdGaussian E` on a finite-dimensional real inner product space `E` and
`Φ = cdf (gaussianReal 0 1)`. Among functions `g` with values in `[0, 1]` almost everywhere and a
given Gaussian integral, a half-space indicator loses the most under a translation `z ↦ z + δ`:

* if `Φ t ≤ ∫ g dγ`, then `Φ (t - ‖δ‖) ≤ ∫ g (z + δ) dγ(z)`;
* if `∫ g dγ ≤ Φ t`, then `∫ g (z + δ) dγ(z) ≤ Φ (t + ‖δ‖)`.

Here `∫` is Lean's totalized Bochner integral, which is `0` when `g` is not almost everywhere
strongly measurable; for a measurable `g` it is the ordinary Gaussian mean. Both bounds are
attained, for `δ ≠ 0` and `u = ‖δ‖⁻¹ • δ`, by the indicators of the half-spaces
`{z | ⟪z, u⟫ ≤ t}` and `{z | -t ≤ ⟪z, u⟫}`, which have mean `Φ t`.

These are the bounds through which Gaussian smoothing controls how fast a smoothed probability
can change: applied to `z ↦ f (x + σ z)` with shift `δ / σ`, they bound the smoothing of `f` at
`x + δ` in terms of its value at `x`, which gives the Lipschitz property of the smoothed probit
and the certified radius of a smoothed classifier.

The lower bound compares `g` with the half-space indicator `h` through the Cameron–Martin
density `r z = exp (⟪z, δ⟫ - ‖δ‖² / 2)` of the translate of `γ`: with
`c = exp (‖δ‖ t - ‖δ‖² / 2)`, the product `(g - h) (r - c)` is almost everywhere nonnegative. The
upper bound is the lower bound for `1 - g` when `g` is almost everywhere strongly measurable;
otherwise the translated integral is `0`, because translations preserve Gaussian null sets.

## Main results

* `TauCeti.Probability.cdf_gaussianReal_sub_norm_le_integral_comp_add_right`: the lower form.
* `TauCeti.Probability.integral_comp_add_right_le_cdf_gaussianReal_add_norm`: the upper form.
* `TauCeti.Probability.integral_indicator_setOf_inner_le_comp_add_right`: the translated mean of
  the indicator of a closed half-space with unit normal.
* `TauCeti.Probability.integral_indicator_setOf_inner_le_and_comp_add_right` and
  `TauCeti.Probability.integral_indicator_setOf_le_inner_and_comp_add_right`: the means and the
  translated means of the extremal half-space indicators.

## References

* J. Cohen, E. Rosenfeld and J. Z. Kolter, *Certified adversarial robustness via randomized
  smoothing*, ICML 2019, arXiv:1902.02918, Lemma 4.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace

namespace TauCeti.Probability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The inner product of `δ` with `‖δ‖⁻¹ • δ` is `‖δ‖`; for `δ = 0` both sides are `0`. -/
private theorem inner_inv_norm_smul_self (δ : E) : ⟪δ, ‖δ‖⁻¹ • δ⟫ = ‖δ‖ := by
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc, inv_mul_mul_self]

/-- The normalization of a nonzero vector is a unit vector. -/
private theorem norm_inv_norm_smul_self {δ : E} (hδ : δ ≠ 0) : ‖‖δ‖⁻¹ • δ‖ = 1 := by
  simpa using norm_smul_inv_norm (𝕜 := ℝ) hδ

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Translated by `δ`, the indicator of the closed half-space `{x | ⟪x, u⟫ ≤ t}` with unit normal
`u` has standard Gaussian mean `Φ (t - ⟪δ, u⟫)`. -/
theorem integral_indicator_setOf_inner_le_comp_add_right {u : E} (hu : ‖u‖ = 1) (δ : E)
    (t : ℝ) :
    ∫ z, {x : E | ⟪x, u⟫ ≤ t}.indicator 1 (z + δ) ∂stdGaussian E =
      cdf (gaussianReal 0 1) (t - ⟪δ, u⟫) := by
  -- The translated indicator is the indicator of the preimage, a half-space with a moved
  -- threshold.
  have hpre : (· + δ) ⁻¹' {x : E | ⟪x, u⟫ ≤ t} = {z : E | ⟪z, u⟫ ≤ t - ⟪δ, u⟫} := by
    ext z
    simp [inner_add_left, le_sub_iff_add_le]
  simp_rw [← indicator_comp_right (· + δ), hpre]
  rw [Pi.one_comp, integral_indicator_one (measurableSet_le (by fun_prop) measurable_const),
    measureReal_stdGaussian_setOf_inner_le hu]

/-- The indicator of the half-space `{x | ⟪x, ‖δ‖⁻¹ • δ⟫ ≤ t}` has standard Gaussian mean `Φ t`,
and its translate by `δ ≠ 0` has mean `Φ (t - ‖δ‖)`: it attains the lower form of the Gaussian
shift inequality. -/
theorem integral_indicator_setOf_inner_le_and_comp_add_right {δ : E} (hδ : δ ≠ 0) (t : ℝ) :
    ∫ z, {x : E | ⟪x, ‖δ‖⁻¹ • δ⟫ ≤ t}.indicator 1 z ∂stdGaussian E =
        cdf (gaussianReal 0 1) t ∧
      ∫ z, {x : E | ⟪x, ‖δ‖⁻¹ • δ⟫ ≤ t}.indicator 1 (z + δ) ∂stdGaussian E =
        cdf (gaussianReal 0 1) (t - ‖δ‖) := by
  have hu := norm_inv_norm_smul_self hδ
  refine ⟨by simpa using integral_indicator_setOf_inner_le_comp_add_right hu 0 t, ?_⟩
  rw [integral_indicator_setOf_inner_le_comp_add_right hu, inner_inv_norm_smul_self δ]

/-- The indicator of the half-space `{x | -t ≤ ⟪x, ‖δ‖⁻¹ • δ⟫}` has standard Gaussian mean `Φ t`,
and its translate by `δ ≠ 0` has mean `Φ (t + ‖δ‖)`: it attains the upper form of the Gaussian
shift inequality. -/
theorem integral_indicator_setOf_le_inner_and_comp_add_right {δ : E} (hδ : δ ≠ 0) (t : ℝ) :
    ∫ z, {x : E | -t ≤ ⟪x, ‖δ‖⁻¹ • δ⟫}.indicator 1 z ∂stdGaussian E =
        cdf (gaussianReal 0 1) t ∧
      ∫ z, {x : E | -t ≤ ⟪x, ‖δ‖⁻¹ • δ⟫}.indicator 1 (z + δ) ∂stdGaussian E =
        cdf (gaussianReal 0 1) (t + ‖δ‖) := by
  -- This is the half-space with the opposite unit normal and threshold `t`.
  have hset : {x : E | -t ≤ ⟪x, ‖δ‖⁻¹ • δ⟫} = {x : E | ⟪x, -(‖δ‖⁻¹ • δ)⟫ ≤ t} := by
    ext x
    simp [inner_neg_right, neg_le]
  have hu : ‖-(‖δ‖⁻¹ • δ)‖ = 1 := by rw [norm_neg, norm_inv_norm_smul_self hδ]
  rw [hset]
  refine ⟨by simpa using integral_indicator_setOf_inner_le_comp_add_right hu 0 t, ?_⟩
  rw [integral_indicator_setOf_inner_le_comp_add_right hu, inner_neg_right,
    inner_inv_norm_smul_self δ, sub_neg_eq_add]

/-- **The Gaussian shift inequality, lower form.** If `g` takes values in `[0, 1]` almost
everywhere and its standard Gaussian integral is at least `Φ t`, then the integral of its
translate by `δ` is at least `Φ (t - ‖δ‖)`. No measurability hypothesis is needed: Lean's
integral of `g` is `0` when `g` is not almost everywhere strongly measurable, and `0 < Φ t`. -/
theorem cdf_gaussianReal_sub_norm_le_integral_comp_add_right {g : E → ℝ}
    (h0 : ∀ᵐ z ∂stdGaussian E, 0 ≤ g z) (h1 : ∀ᵐ z ∂stdGaussian E, g z ≤ 1) {t : ℝ}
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
  set c : ℝ := exp (s * t - s ^ 2 / 2)
  have hg1 : ∀ᵐ z ∂stdGaussian E, ‖g z‖ ≤ 1 := by
    filter_upwards [h0, h1] with z hz0 hz1
    rwa [Real.norm_eq_abs, abs_of_nonneg hz0]
  have hh1 : ∀ z, ‖h z‖ ≤ 1 := fun z => norm_indicator_le_norm_self _ z |>.trans_eq (by simp)
  have hgi : Integrable g (stdGaussian E) := .of_bound hg 1 hg1
  have hhi : Integrable h (stdGaussian E) := (integrable_const (1 : ℝ)).indicator hH
  have hr := integrable_exp_inner_sub_stdGaussian δ
  have hrg : Integrable (fun z => r z * g z) (stdGaussian E) := hr.mul_bdd hg hg1
  have hrh : Integrable (fun z => r z * h z) (stdGaussian E) :=
    hr.mul_bdd hhi.aestronglyMeasurable (.of_forall hh1)
  -- Pointwise, `(g - h) (r - c) ≥ 0` since `r` is monotone in the coordinate `⟪z, u⟫`.
  have hpt : ∀ᵐ z ∂stdGaussian E, c * (g z - h z) ≤ r z * g z - r z * h z := by
    filter_upwards [h0, h1] with z hz0 hz1
    have hmono : Monotone fun a : ℝ => exp (s * a - s ^ 2 / 2) := fun a b hab =>
      exp_le_exp.2 (by nlinarith [norm_nonneg δ])
    have hkey := sub_ite_mul_sub_nonneg_of_monotone hmono hz0 hz1 ⟪z, u⟫ t
    have hhz : h z = if ⟪z, u⟫ ≤ t then 1 else 0 := by simp [h, H, indicator_apply]
    rw [← hhz, ← hzδ] at hkey
    linarith
  -- The weighted means are the translated means, by the Cameron–Martin formula.
  have hgδ : ∫ z, g (z + δ) ∂stdGaussian E = ∫ z, r z * g z ∂stdGaussian E :=
    integral_comp_add_right_stdGaussian g δ
  have hhδ : ∫ z, r z * h z ∂stdGaussian E = cdf (gaussianReal 0 1) (t - s) :=
    (integral_comp_add_right_stdGaussian h δ).symm.trans
      (integral_indicator_setOf_inner_le_and_comp_add_right hδ t).2
  have hmean : ∫ z, h z ∂stdGaussian E = cdf (gaussianReal 0 1) t :=
    (integral_indicator_setOf_inner_le_and_comp_add_right hδ t).1
  calc cdf (gaussianReal 0 1) (t - s)
      = ∫ z, r z * h z ∂stdGaussian E := hhδ.symm
    _ ≤ ∫ z, r z * h z ∂stdGaussian E +
          c * (∫ z, g z ∂stdGaussian E - ∫ z, h z ∂stdGaussian E) :=
        le_add_of_nonneg_right (mul_nonneg (exp_nonneg _) (sub_nonneg.2 (hmean ▸ ht)))
    _ = ∫ z, r z * h z ∂stdGaussian E + ∫ z, c * (g z - h z) ∂stdGaussian E := by
        rw [integral_const_mul, integral_sub hgi hhi]
    _ ≤ ∫ z, r z * h z ∂stdGaussian E + ∫ z, (r z * g z - r z * h z) ∂stdGaussian E :=
        add_le_add_right (integral_mono_ae ((hgi.sub hhi).const_mul c) (hrg.sub hrh) hpt) _
    _ = ∫ z, g (z + δ) ∂stdGaussian E := by
        rw [integral_sub hrg hrh, hgδ, add_sub_cancel]

/-- **The Gaussian shift inequality, upper form.** If `g` takes values in `[0, 1]` almost
everywhere and its standard Gaussian integral is at most `Φ t`, then the integral of its
translate by `δ` is at most `Φ (t + ‖δ‖)`. No measurability hypothesis is needed: when `g` is not
almost everywhere strongly measurable, neither is its translate, whose integral is then `0`. -/
theorem integral_comp_add_right_le_cdf_gaussianReal_add_norm {g : E → ℝ}
    (h0 : ∀ᵐ z ∂stdGaussian E, 0 ≤ g z) (h1 : ∀ᵐ z ∂stdGaussian E, g z ≤ 1) {t : ℝ}
    (ht : ∫ z, g z ∂stdGaussian E ≤ cdf (gaussianReal 0 1) t) (δ : E) :
    ∫ z, g (z + δ) ∂stdGaussian E ≤ cdf (gaussianReal 0 1) (t + ‖δ‖) := by
  -- Translations preserve Gaussian null sets, so `g` and its translate are almost everywhere
  -- strongly measurable together; otherwise the translated integral is zero.
  have hqmp : ∀ y : E, QuasiMeasurePreserving (· + y) (stdGaussian E) (stdGaussian E) :=
    fun y => by simpa [add_comm] using quasiMeasurePreserving_add_smul_stdGaussian y one_ne_zero
  by_cases hg : AEStronglyMeasurable g (stdGaussian E)
  swap
  · have hgδ : ¬ AEStronglyMeasurable (fun z => g (z + δ)) (stdGaussian E) := fun h =>
      hg (by simpa [Function.comp_def] using h.comp_quasiMeasurePreserving (hqmp (-δ)))
    rw [integral_undef fun hi => hgδ hi.1]
    exact cdf_nonneg _ _
  -- Otherwise apply the lower form to the complementary function `1 - g` at `-t`.
  have hg1 : ∀ᵐ z ∂stdGaussian E, ‖g z‖ ≤ 1 := by
    filter_upwards [h0, h1] with z hz0 hz1
    rwa [Real.norm_eq_abs, abs_of_nonneg hz0]
  have hcompl : ∀ k : E → ℝ, AEStronglyMeasurable k (stdGaussian E) →
      (∀ᵐ z ∂stdGaussian E, ‖k z‖ ≤ 1) →
      ∫ z, (1 - k z) ∂stdGaussian E = 1 - ∫ z, k z ∂stdGaussian E := fun k hk hk1 => by
    rw [integral_sub (integrable_const 1) (.of_bound hk 1 hk1)]
    simp
  have hlow := cdf_gaussianReal_sub_norm_le_integral_comp_add_right (g := fun z => 1 - g z)
    (h1.mono fun z hz => sub_nonneg.2 hz) (h0.mono fun z hz => by linarith)
    (t := -t) (by rw [hcompl g hg hg1, cdf_gaussianReal_zero_one_neg]; linarith) δ
  rw [hcompl (fun z => g (z + δ)) (hg.comp_quasiMeasurePreserving (hqmp δ)) ((hqmp δ).ae hg1),
    ← neg_add', cdf_gaussianReal_zero_one_neg] at hlow
  linarith

end TauCeti.Probability
