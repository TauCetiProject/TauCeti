/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Quantile
public import TauCeti.Probability.RandomizedSmoothing.Basic

/-!
# Lipschitz bounds for Gaussian smoothing

Write `Φ = cdf (gaussianReal 0 1)` for the standard Gaussian cdf and `Φ⁻¹` for its quantile, the
probit. For a function `f` with values in `[0, 1]` and a noise scale `σ ≠ 0`, the Gaussian shift
inequality bounds how far the smoothing `smooth σ f` can move between two points, and it does so
uniformly on the probit scale:

* if `smooth σ f` takes values in `(0, 1)`, then `x ↦ Φ⁻¹ (smooth σ f x)` is
  `|σ|⁻¹`-Lipschitz;
* if `f` is measurable, then `smooth σ f` itself is `(|σ| √(2π))⁻¹`-Lipschitz, since `Φ` is
  `(√(2π))⁻¹`-Lipschitz and, by the positivity trichotomy, `smooth σ f` is either constant or
  takes values in `(0, 1)`.

Both constants are the least ones valid for all such `f` once `E` is nontrivial. They are
attained by the indicator of a closed half-space `{y | ⟪y, u⟫ ≤ b}` with unit normal `u`, whose
smoothing is `x ↦ Φ ((b - ⟪x, u⟫) / |σ|)`: its probit is affine with slope `|σ|⁻¹` along `u`,
and at the boundary its smoothing has derivative `-(|σ| √(2π))⁻¹` along `u`.

The Lipschitz probit is the bound behind the certified radius of a smoothed classifier: a class
probability that is at least `p` at `x` stays above `Φ (Φ⁻¹ p - ‖δ‖ / |σ|)` at `x + δ`.

## Main results

* `TauCeti.Probability.RandomizedSmoothing.lipschitzWith_quantile_gaussianReal_smooth`: the
  probit of a smoothing is `|σ|⁻¹`-Lipschitz.
* `TauCeti.Probability.RandomizedSmoothing.lipschitzWith_smooth`: a smoothing is
  `(|σ| √(2π))⁻¹`-Lipschitz.
* `TauCeti.Probability.RandomizedSmoothing.smooth_indicator_setOf_inner_le`: the smoothing of a
  half-space indicator.
* `TauCeti.Probability.RandomizedSmoothing.isLeast_lipschitzWith_quantile_gaussianReal_smooth`
  and `TauCeti.Probability.RandomizedSmoothing.isLeast_lipschitzWith_smooth`: both Lipschitz
  constants are sharp.

## References

* H. Salman, G. Yang, J. Li, P. Zhang, H. Zhang, I. Razenshteyn and S. Bubeck, *Provably robust
  deep learning via adversarially trained smoothed classifiers*, NeurIPS 2019, arXiv:1906.04584,
  Appendix A, Lemma 1 (the weaker constant `√(2/π) / σ` for the smoothing) and Lemma 2 (the
  probit, for `σ = 1`).
* J. Cohen, E. Rosenfeld and J. Z. Kolter, *Certified adversarial robustness via randomized
  smoothing*, ICML 2019, arXiv:1902.02918, Lemma 4.
* A prior formalization of the Lipschitz probit over `EuclideanSpace ℝ (Fin (n + 1))` is
  `smoothing_probit_lipschitz` in lean4-mlir (https://github.com/brettkoonce/lean4-mlir,
  `LeanMlir/Proofs/Certificates/Smoothing/Gaussian.lean`, BSD-3 licensed).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal RealInnerProductSpace

namespace TauCeti.Probability.RandomizedSmoothing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {σ : ℝ} {f : E → ℝ}

/-! ### Upper bounds -/

/-- **The smoothed probit is Lipschitz.** If `f` takes values in `[0, 1]` and its smoothing at
noise scale `σ ≠ 0` takes values in `(0, 1)`, then the probit `x ↦ Φ⁻¹ (smooth σ f x)` of the
smoothing is `|σ|⁻¹`-Lipschitz. -/
theorem lipschitzWith_quantile_gaussianReal_smooth (hσ : σ ≠ 0) (h0 : ∀ z, 0 ≤ f z)
    (h1 : ∀ z, f z ≤ 1) (hp : ∀ x, smooth σ f x ∈ Ioo 0 1) :
    LipschitzWith |σ|⁻¹.toNNReal fun x => (gaussianReal 0 1).quantile (smooth σ f x) := by
  refine LipschitzWith.of_le_add_mul' _ fun x y => ?_
  set t := (gaussianReal 0 1).quantile (smooth σ f x)
  -- The shift inequality from `x` to `y = x + (y - x)` moves `Φ t = smooth σ f x` down by at
  -- most `‖y - x‖ / |σ|` on the probit scale.
  have h := cdf_gaussianReal_sub_norm_div_le_smooth_add h0 h1 hσ
    (cdf_quantile_gaussianReal 0 one_ne_zero (hp x)).le (y - x)
  rw [add_sub_cancel] at h
  have h' : t - ‖y - x‖ / |σ| ≤ (gaussianReal 0 1).quantile (smooth σ f y) := by
    simpa only [quantile_cdf_gaussianReal 0 one_ne_zero] using
      Measure.monotoneOn_quantile (gaussianReal 0 1)
        ⟨cdf_gaussianReal_pos 0 one_ne_zero _, cdf_gaussianReal_lt_one 0 one_ne_zero _⟩ (hp y) h
  rw [← dist_eq_norm, dist_comm, div_eq_inv_mul] at h'
  linarith

/-- **Gaussian smoothing is Lipschitz.** At noise scale `σ ≠ 0`, the smoothing of a measurable
function with values in `[0, 1]` is `(|σ| √(2π))⁻¹`-Lipschitz. -/
theorem lipschitzWith_smooth (hσ : σ ≠ 0) (hf : Measurable f) (h0 : ∀ z, 0 ≤ f z)
    (h1 : ∀ z, f z ≤ 1) : LipschitzWith (|σ| * √(2 * π))⁻¹.toNNReal (smooth σ f) := by
  rcases smooth_trichotomy hf h0 h1 hσ with ⟨-, h⟩ | ⟨-, h⟩ | hp
  · rw [funext h]
    exact (LipschitzWith.const 0).weaken bot_le
  · rw [funext h]
    exact (LipschitzWith.const 1).weaken bot_le
  -- In the interior case the smoothing is `Φ` composed with its own probit.
  have hK : (|σ| * √(2 * π))⁻¹.toNNReal = (√(2 * π * (1 : ℝ≥0)))⁻¹.toNNReal * |σ|⁻¹.toNNReal := by
    rw [← Real.toNNReal_mul (by positivity), NNReal.coe_one, mul_one, mul_inv, mul_comm]
  rw [hK]
  convert (lipschitzWith_cdf_gaussianReal 0 one_ne_zero).comp
    (lipschitzWith_quantile_gaussianReal_smooth hσ h0 h1 hp) using 1
  funext x
  exact (cdf_quantile_gaussianReal 0 one_ne_zero (hp x)).symm

/-! ### Half-space indicators and sharpness -/

/-- The smoothing at noise scale `σ ≠ 0` of the indicator of the closed half-space
`{y | ⟪y, u⟫ ≤ b}` with unit normal `u` is `x ↦ Φ ((b - ⟪x, u⟫) / |σ|)`. -/
theorem smooth_indicator_setOf_inner_le {u : E} (hu : ‖u‖ = 1) (b : ℝ) (hσ : σ ≠ 0) (x : E) :
    smooth σ ({y : E | ⟪y, u⟫ ≤ b}.indicator 1) x =
      cdf (gaussianReal 0 1) ((b - ⟪x, u⟫) / |σ|) := by
  have hσ' : 0 < |σ| := abs_pos.2 hσ
  -- The noisy input `x + σ • z` lies in the half-space exactly when `z` lies in the half-space
  -- with unit normal `(|σ|⁻¹ * σ) • u` and threshold `(b - ⟪x, u⟫) / |σ|`.
  have hset : (fun z => x + σ • z) ⁻¹' {y : E | ⟪y, u⟫ ≤ b} =
      {z : E | ⟪z, (|σ|⁻¹ * σ) • u⟫ ≤ (b - ⟪x, u⟫) / |σ|} := by
    ext z
    simp only [mem_preimage, mem_ofPred_eq, inner_add_left, real_inner_smul_left,
      real_inner_smul_right]
    rw [show |σ|⁻¹ * σ * ⟪z, u⟫ = σ * ⟪z, u⟫ / |σ| by ring,
      div_le_div_iff_of_pos_right hσ']
    constructor <;> intro h <;> linarith
  have hnorm : ‖(|σ|⁻¹ * σ) • u‖ = 1 := by
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_mul, abs_inv, abs_abs,
      inv_mul_cancel₀ hσ'.ne']
  rw [smooth_def]
  simp_rw [← indicator_comp_right (fun z => x + σ • z), hset]
  rw [Pi.one_comp, integral_indicator_one (measurableSet_le (by fun_prop) measurable_const),
    measureReal_stdGaussian_setOf_inner_le hnorm]

/-- The probit of the smoothing at noise scale `σ ≠ 0` of the indicator of the closed
half-space `{y | ⟪y, u⟫ ≤ b}` with unit normal `u` is the affine function
`x ↦ (b - ⟪x, u⟫) / |σ|`. -/
theorem quantile_gaussianReal_smooth_indicator_setOf_inner_le {u : E} (hu : ‖u‖ = 1) (b : ℝ)
    (hσ : σ ≠ 0) (x : E) :
    (gaussianReal 0 1).quantile (smooth σ ({y : E | ⟪y, u⟫ ≤ b}.indicator 1) x) =
      (b - ⟪x, u⟫) / |σ| := by
  rw [smooth_indicator_setOf_inner_le hu b hσ, quantile_cdf_gaussianReal 0 one_ne_zero]

/-- **The Lipschitz constant of the smoothed probit is sharp.** On a nontrivial space, `|σ|⁻¹` is
the least constant `K` such that, for every `f` with values in `[0, 1]` whose smoothing at noise
scale `σ ≠ 0` takes values in `(0, 1)`, the probit of the smoothing is `K`-Lipschitz. -/
theorem isLeast_lipschitzWith_quantile_gaussianReal_smooth [Nontrivial E] (hσ : σ ≠ 0) :
    IsLeast {K : ℝ≥0 | ∀ f : E → ℝ, (∀ z, 0 ≤ f z) → (∀ z, f z ≤ 1) →
        (∀ x, smooth σ f x ∈ Ioo 0 1) →
        LipschitzWith K fun x => (gaussianReal 0 1).quantile (smooth σ f x)}
      |σ|⁻¹.toNNReal := by
  refine ⟨fun f h0 h1 hp => lipschitzWith_quantile_gaussianReal_smooth hσ h0 h1 hp,
    fun K hK => ?_⟩
  obtain ⟨u, hu⟩ := exists_norm_eq E zero_le_one
  -- Along `u`, the probit of the smoothed half-space indicator moves by `|σ|⁻¹` per unit.
  have h := (hK ({y : E | ⟪y, u⟫ ≤ 0}.indicator 1)
    (fun z => indicator_nonneg (fun _ _ => zero_le_one) z)
    (fun z => indicator_le_self' (fun _ _ => zero_le_one) z)
    (fun x => by
      rw [smooth_indicator_setOf_inner_le hu 0 hσ]
      exact ⟨cdf_gaussianReal_pos 0 one_ne_zero _, cdf_gaussianReal_lt_one 0 one_ne_zero _⟩)
    ).dist_le_mul u 0
  simp only [quantile_gaussianReal_smooth_indicator_setOf_inner_le hu 0 hσ, dist_zero_right, hu,
    real_inner_self_eq_norm_sq, inner_zero_left, mul_one, Real.dist_eq] at h
  rw [Real.toNNReal_le_iff_le_coe]
  simpa [abs_div] using h

/-- **The Lipschitz constant of Gaussian smoothing is sharp.** On a nontrivial space,
`(|σ| √(2π))⁻¹` is the least constant `K` such that, at noise scale `σ ≠ 0`, the smoothing of
every measurable function with values in `[0, 1]` is `K`-Lipschitz. It is attained by the
indicator of a half-space at its boundary. -/
theorem isLeast_lipschitzWith_smooth [Nontrivial E] (hσ : σ ≠ 0) :
    IsLeast {K : ℝ≥0 | ∀ f : E → ℝ, Measurable f → (∀ z, 0 ≤ f z) → (∀ z, f z ≤ 1) →
        LipschitzWith K (smooth σ f)}
      (|σ| * √(2 * π))⁻¹.toNNReal := by
  refine ⟨fun f hf h0 h1 => lipschitzWith_smooth hσ hf h0 h1, fun K hK => ?_⟩
  obtain ⟨u, hu⟩ := exists_norm_eq E zero_le_one
  set g : E → ℝ := {y : E | ⟪y, u⟫ ≤ 0}.indicator 1
  have hg := hK g ((measurable_const.indicator
      (measurableSet_le (by fun_prop) measurable_const)))
    (fun z => indicator_nonneg (fun _ _ => zero_le_one) z)
    (fun z => indicator_le_self' (fun _ _ => zero_le_one) z)
  -- Along the line `s ↦ s • u`, the smoothing is `s ↦ Φ (-s / |σ|)` and is still `K`-Lipschitz.
  have hline : (fun s : ℝ => smooth σ g (s • u)) = fun s => cdf (gaussianReal 0 1) (-s / |σ|) := by
    ext s
    rw [smooth_indicator_setOf_inner_le hu 0 hσ, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hu]
    congr 1
    ring
  have hlip : LipschitzWith K fun s : ℝ => smooth σ g (s • u) :=
    LipschitzWith.of_dist_le_mul fun s t => by
      refine (hg.dist_le_mul _ _).trans_eq ?_
      rw [dist_eq_norm, ← sub_smul, norm_smul, hu, mul_one, ← dist_eq_norm]
  -- Its derivative at the boundary point `s = 0` has absolute value `(|σ| √(2π))⁻¹`.
  have hderiv : HasDerivAt (fun s : ℝ => smooth σ g (s • u))
      (gaussianPDFReal 0 1 (-0 / |σ|) * (-1 / |σ|)) 0 := by
    rw [hline]
    exact (hasDerivAt_cdf_gaussianReal 0 one_ne_zero _).comp 0 ((hasDerivAt_neg 0).div_const _)
  have h := norm_deriv_le_of_lipschitz (x₀ := 0) hlip
  rw [hderiv.deriv] at h
  rw [Real.toNNReal_le_iff_le_coe]
  simpa [abs_div, mul_comm, abs_of_nonneg (Real.sqrt_nonneg π),
    abs_of_nonneg (Real.sqrt_nonneg 2)] using h

end TauCeti.Probability.RandomizedSmoothing
