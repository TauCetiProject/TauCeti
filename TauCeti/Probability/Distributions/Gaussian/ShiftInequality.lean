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
public import TauCeti.Probability.Quantile

import TauCeti.Analysis.InnerProductSpace.UnitVector
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Quantile
import TauCeti.Statistics.Testing.NeymanPearson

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

On the line, applied to the tail function `z ↦ μ {ω | z ≤ a ω}` of a random variable `a` on a
probability space, the upper form says that adding a constant `δ ≥ 0` to `a` raises
`Φ⁻¹ (∫ Φ (a ω) dμ)` by at most `δ`.

## Main results

* `TauCeti.Probability.cdf_gaussianReal_sub_norm_le_integral_comp_add_right`: the lower form.
* `TauCeti.Probability.integral_comp_add_right_le_cdf_gaussianReal_add_norm`: the upper form.
* `TauCeti.Probability.integral_indicator_setOf_inner_le_comp_add_right`: the translated mean of
  the indicator of a closed half-space with unit normal.
* `TauCeti.Probability.integral_indicator_setOf_inner_le_and_comp_add_right` and
  `TauCeti.Probability.integral_indicator_setOf_le_inner_and_comp_add_right`: the means and the
  translated means of the extremal half-space indicators.
* `TauCeti.Probability.integral_cdf_gaussianReal_add_le` and
  `TauCeti.Probability.quantile_integral_cdf_gaussianReal_le_add`: the shift inequality for
  averages `∫ Φ (a ω) dμ` of the normal distribution function.

## References

* J. Cohen, E. Rosenfeld and J. Z. Kolter, *Certified adversarial robustness via randomized
  smoothing*, ICML 2019, arXiv:1902.02918, Lemma 4.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal RealInnerProductSpace

namespace TauCeti.Probability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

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
  have hu : ‖‖δ‖⁻¹ • δ‖ = 1 := norm_smul_inv_norm hδ
  refine ⟨by simpa using integral_indicator_setOf_inner_le_comp_add_right hu 0 t, ?_⟩
  rw [integral_indicator_setOf_inner_le_comp_add_right hu, real_inner_comm,
    real_inner_inv_norm_smul_self]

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
  have hu : ‖-(‖δ‖⁻¹ • δ)‖ = 1 := by rw [norm_neg]; exact norm_smul_inv_norm hδ
  rw [hset]
  refine ⟨by simpa using integral_indicator_setOf_inner_le_comp_add_right hu 0 t, ?_⟩
  rw [integral_indicator_setOf_inner_le_comp_add_right hu, inner_neg_right, real_inner_comm,
    real_inner_inv_norm_smul_self, sub_neg_eq_add]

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
  -- Compare `g` with the half-space indicator `h` via the Cameron–Martin density `r`.
  set s := ‖δ‖
  set u : E := s⁻¹ • δ
  have hzδ : ∀ z, ⟪z, δ⟫ = s * ⟪z, u⟫ := fun z => by
    rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 hδ), one_mul]
  set H := {x : E | ⟪x, u⟫ ≤ t}
  set h : E → ℝ := H.indicator 1
  set r : E → ℝ := fun z => exp (⟪z, δ⟫ - s ^ 2 / 2)
  set c : ℝ := exp (s * t - s ^ 2 / 2)
  have hg1 : ∀ᵐ z ∂stdGaussian E, ‖g z‖ ≤ 1 :=
    (h0.and h1).mono fun z hz => abs_le.2 ⟨by linarith [hz.1], hz.2⟩
  have hgi : Integrable g (stdGaussian E) := .of_bound hg 1 hg1
  have hhi : Integrable h (stdGaussian E) :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_le (by fun_prop) measurable_const)
  have hr := integrable_exp_inner_sub_stdGaussian δ
  have hrg : Integrable (fun z => r z * g z) (stdGaussian E) := hr.mul_bdd hg hg1
  have hrh : Integrable (fun z => r z * h z) (stdGaussian E) :=
    hr.mul_bdd (c := 1) hhi.aestronglyMeasurable
      (.of_forall fun z => (norm_indicator_le_norm_self _ z).trans_eq (by simp))
  -- Pointwise, `(g - h) (r - c) ≥ 0` since `r` is monotone in the coordinate `⟪z, u⟫`.
  have hpt : ∀ᵐ z ∂stdGaussian E, c * (g z - h z) ≤ r z * g z - r z * h z := by
    filter_upwards [h0, h1] with z hz0 hz1
    have hmono : StrictMono fun a : ℝ => exp (s * a - s ^ 2 / 2) := fun a b hab =>
      exp_lt_exp.2 (by nlinarith [norm_pos_iff.2 hδ])
    have hrz : r z = exp (s * ⟪z, u⟫ - s ^ 2 / 2) := by rw [← hzδ]
    linarith [sub_mul_sub_nonneg_of_lt_imp hz0 hz1 (u := h z) (a := c) (b := r z)
      ⟨fun hlt => by simp [h, H, (hmono.lt_iff_lt.1 (hrz ▸ hlt)).le],
        fun hlt => by simp [h, H, (hmono.lt_iff_lt.1 (hrz ▸ hlt)).not_ge]⟩]
  -- The weighted means are the translated means, by the Cameron–Martin formula.
  have hgδ : ∫ z, g (z + δ) ∂stdGaussian E = ∫ z, r z * g z ∂stdGaussian E :=
    integral_comp_add_right_stdGaussian g δ
  obtain ⟨hmean, hhδ⟩ := integral_indicator_setOf_inner_le_and_comp_add_right hδ t
  calc cdf (gaussianReal 0 1) (t - s)
      = ∫ z, r z * h z ∂stdGaussian E :=
        hhδ.symm.trans (integral_comp_add_right_stdGaussian h δ)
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
  have hg1 : ∀ᵐ z ∂stdGaussian E, ‖g z‖ ≤ 1 :=
    (h0.and h1).mono fun z hz => abs_le.2 ⟨by linarith [hz.1], hz.2⟩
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

/-! ### Averages of the normal distribution function -/

section Averages

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {a : Ω → ℝ}

/-- Against a probability measure, the average of a nondegenerate Gaussian distribution function
along an almost everywhere measurable function lies strictly between `0` and `1`. -/
theorem integral_cdf_gaussianReal_mem_Ioo (ha : AEMeasurable a μ) (m : ℝ) {v : ℝ≥0}
    (hv : v ≠ 0) : ∫ ω, cdf (gaussianReal m v) (a ω) ∂μ ∈ Ioo 0 1 := by
  have hint : Integrable (fun ω ↦ cdf (gaussianReal m v) (a ω)) μ :=
    memLp_one_iff_integrable.1 (Measure.memLp_cdf_comp _ ha 1)
  obtain ⟨ω₁, h₁⟩ := exists_le_integral hint
  obtain ⟨ω₂, h₂⟩ := exists_integral_le hint
  exact ⟨(cdf_gaussianReal_pos m hv _).trans_le h₁, h₂.trans_lt (cdf_gaussianReal_lt_one m hv _)⟩

/-- **The shift inequality for averages of the normal distribution function.** For an almost
everywhere measurable function `a` on a probability space and `δ ≥ 0`, if `∫ Φ (a ω) dμ ≤ Φ t`,
then `∫ Φ (a ω + δ) dμ ≤ Φ (t + δ)`. -/
theorem integral_cdf_gaussianReal_add_le (ha : AEMeasurable a μ) {t δ : ℝ} (hδ : 0 ≤ δ)
    (ht : ∫ ω, cdf (gaussianReal 0 1) (a ω) ∂μ ≤ cdf (gaussianReal 0 1) t) :
    ∫ ω, cdf (gaussianReal 0 1) (a ω + δ) ∂μ ≤ cdf (gaussianReal 0 1) (t + δ) := by
  -- By Fubini, the average of `Φ (a + c)` is the Gaussian mean of a translated tail of `a`.
  have key (c : ℝ) : ∫ ω, cdf (gaussianReal 0 1) (a ω + c) ∂μ =
      ∫ z, (μ.map a).real (Ici (z + -c)) ∂stdGaussian ℝ := by
    calc ∫ ω, cdf (gaussianReal 0 1) (a ω + c) ∂μ
        = ∫ x, cdf (gaussianReal 0 1) x ∂(μ.map fun ω ↦ a ω + c) :=
          (integral_map (ha.add_const c)
            (monotone_cdf _).measurable.aestronglyMeasurable).symm
      _ = ∫ z, (μ.map fun ω ↦ a ω + c).real (Ici z) ∂stdGaussian ℝ := by
          rw [stdGaussian_real, Measure.integral_measureReal_Ici]
          simp only [cdf_eq_real]
      _ = _ := by
          refine integral_congr_ae (.of_forall fun z ↦ ?_)
          simp only [measureReal_def]
          rw [Measure.map_apply_of_aemeasurable (ha.add_const c) measurableSet_Ici,
            Measure.map_apply_of_aemeasurable ha measurableSet_Ici]
          congr 2
          ext ω
          simp [← sub_eq_add_neg]
  have h₀ : ∫ z, (μ.map a).real (Ici z) ∂stdGaussian ℝ ≤ cdf (gaussianReal 0 1) t := by
    simpa only [add_zero, neg_zero] using (key 0).symm.trans_le (by simpa only [add_zero] using ht)
  have h := integral_comp_add_right_le_cdf_gaussianReal_add_norm
    (.of_forall fun _ ↦ measureReal_nonneg) (.of_forall fun _ ↦ measureReal_le_one) h₀ (-δ)
  rwa [norm_neg, Real.norm_of_nonneg hδ, ← key δ] at h

/-- The shift inequality for averages on the probit scale: if `b ≤ a + δ` almost everywhere, with
`δ ≥ 0` and `a`, `b` almost everywhere measurable on a probability space, then
`Φ⁻¹ (∫ Φ (b ω) dμ) ≤ Φ⁻¹ (∫ Φ (a ω) dμ) + δ`. So the map `a ↦ Φ⁻¹ (∫ Φ (a ω) dμ)` is monotone and
`1`-Lipschitz for the uniform distance. -/
theorem quantile_integral_cdf_gaussianReal_le_add {b : Ω → ℝ} (ha : AEMeasurable a μ)
    (hb : AEMeasurable b μ) {δ : ℝ} (hδ : 0 ≤ δ) (hab : ∀ᵐ ω ∂μ, b ω ≤ a ω + δ) :
    (gaussianReal 0 1).quantile (∫ ω, cdf (gaussianReal 0 1) (b ω) ∂μ) ≤
      (gaussianReal 0 1).quantile (∫ ω, cdf (gaussianReal 0 1) (a ω) ∂μ) + δ := by
  have hIa := integral_cdf_gaussianReal_mem_Ioo ha 0 one_ne_zero
  have hIb := integral_cdf_gaussianReal_mem_Ioo hb 0 one_ne_zero
  rw [Measure.quantile_le_iff _ hIb.1 hIb.2]
  calc ∫ ω, cdf (gaussianReal 0 1) (b ω) ∂μ
      ≤ ∫ ω, cdf (gaussianReal 0 1) (a ω + δ) ∂μ :=
        integral_mono_ae (memLp_one_iff_integrable.1 (Measure.memLp_cdf_comp _ hb 1))
          (memLp_one_iff_integrable.1 (Measure.memLp_cdf_comp _ (ha.add_const δ) 1))
          (hab.mono fun _ h ↦ monotone_cdf _ h)
    _ ≤ _ := integral_cdf_gaussianReal_add_le ha hδ
        (cdf_quantile_gaussianReal 0 one_ne_zero hIa).ge

end Averages

end TauCeti.Probability
