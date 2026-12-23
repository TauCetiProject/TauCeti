/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.FisherInformation.Basic
public import TauCeti.Probability.DenoisingDiffusion.SmoothedDensity

import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Gradient.Convolution
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# The Fisher information of a sum of independent variables

Let `X` and `Y` be independent with positive `C¹` densities `p` and `q` on a finite-dimensional
real inner product space, both bounded with bounded gradients. Their sum has the density
`r = p ⋆ q`. This file proves **Stam's weighted Fisher information inequality**

`J(r) ≤ λ² J(p) + (1 - λ)² J(q)`

for every real `λ`, with `J` the location Fisher information `∫⁻ ‖∇f‖² / f`. No moment of `p` or
`q` is needed.

The main application is to Gaussian smoothing. Let `X` and `Y` have laws `μ` and `ν` on
`EuclideanSpace ℝ ι`, let `c` be a signal level and `s, u > 0`. Then `c • X + √s • Z₁` and
`c • Y + √u • Z₂`, with independent standard Gaussian noises, have the positive smooth densities
`p = smoothedDensity μ c √s` and `q = smoothedDensity ν c √u`, and their sum, which has the law of
`c • (X + Y) + √(s + u) • Z`, has the density `r = smoothedDensity (μ ∗ ν) c √(s + u) = p ⋆ q`.
These densities satisfy the hypotheses above for any laws `μ` and `ν`.

The proof is Blachman's. Differentiating `r = p ⋆ q` on either factor gives
`∇r(z) = ∫ q(z - y) ∇p(y) dy = ∫ p(y) ∇q(z - y) dy`, so for each `z`

`∇r(z) = ∫ p(y) q(z - y) (λ ∇ log p(y) + (1 - λ) ∇ log q(z - y)) dy`,

the score of the sum is the conditional mean of `λ ∇ log p(X) + (1 - λ) ∇ log q(Y)` given
`X + Y = z`. By the Cauchy–Schwarz inequality against the weight `p(y) q(z - y)`, of total mass
`r(z)`, `‖∇r(z)‖² / r(z)` is at most
`∫ p(y) q(z - y) ‖λ ∇ log p(y) + (1 - λ) ∇ log q(z - y)‖² dy`. Integrating in `z` and substituting
`y' = z - y` turns the right side into the second moment of `λ ∇ log p(X) + (1 - λ) ∇ log q(Y)`
for independent `X`, `Y`. Its cross term vanishes because a score has mean zero
(`Differentiable.integral_gradient_eq_zero_of_integrable`), which leaves
`λ² J(p) + (1 - λ)² J(q)`.

## Main results

* `TauCeti.locationFisherInformation_convolution_le`: Stam's weighted inequality
  `J(p ⋆ q) ≤ λ² J(p) + (1 - λ)² J(q)` for positive bounded `C¹` probability densities with
  bounded gradients.
* `TauCeti.locationFisherInformation_smoothedDensity_conv_le`: its form for Gaussian-smoothed
  laws, `J(r) ≤ λ² J(p) + (1 - λ)² J(q)`.

## References

* N. M. Blachman, *The convolution inequality for entropy powers*, IEEE Trans. Inform. Theory
  **11** (1965), 267–271.
* O. Rioul, *Information theoretic proofs of entropy power inequalities*, IEEE Trans. Inform.
  Theory **57** (2011), 33–55, arXiv:0704.1751v2, Proposition 3, (17c), p. 8, and §II-C, p. 12–13.
-/

public section

noncomputable section

open ContinuousLinearMap MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Convolution ENNReal Gradient RealInnerProductSpace

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [MeasureSpace F] [FiniteDimensional ℝ F] [BorelSpace F] [(volume : Measure F).IsAddHaarMeasure]

/-- **Blachman's pointwise bound.** At each point `z`, the convolution `r = p ⋆ q` satisfies
`‖∇r(z)‖² / r(z) ≤ ∫ p(y) q(z - y) ‖λ ∇ log p(y) + (1 - λ) ∇ log q(z - y)‖² dy`: the score
`∇ log r(z)` is the mean of `λ ∇ log p(y) + (1 - λ) ∇ log q(z - y)` against the weight
`p(y) q(z - y)` of mass `r(z)`, so this is the Cauchy–Schwarz inequality. -/
private theorem ofReal_norm_gradient_convolution_sq_div_le {p q : F → ℝ} {Mp Mp' Mq Mq' : ℝ}
    (hp0 : ∀ y, 0 < p y) (hq0 : ∀ y, 0 < q y) (hpi : Integrable p) (hqi : Integrable q)
    (hpd : ContDiff ℝ 1 p) (hqd : ContDiff ℝ 1 q) (hpM : ∀ y, |p y| ≤ Mp)
    (hp'M : ∀ y, ‖∇ p y‖ ≤ Mp') (hqM : ∀ y, |q y| ≤ Mq) (hq'M : ∀ y, ‖∇ q y‖ ≤ Mq') (l : ℝ)
    (z : F) :
    ENNReal.ofReal (‖∇ (p ⋆[mul ℝ ℝ] q) z‖ ^ 2 / (p ⋆[mul ℝ ℝ] q) z) ≤
      ∫⁻ y, ENNReal.ofReal (p y * q (z - y) *
        ‖l • (p y)⁻¹ • ∇ p y + (1 - l) • (q (z - y))⁻¹ • ∇ q (z - y)‖ ^ 2) := by
  have hi1 : Integrable fun y ↦ l • q (z - y) • ∇ p y :=
    ((hqi.comp_sub_left z).smul_bdd Mp' (measurable_gradient p).aestronglyMeasurable
      (.of_forall hp'M)).smul l
  have hi2 : Integrable fun y ↦ (1 - l) • p y • ∇ q (z - y) :=
    (hpi.smul_bdd Mq' ((measurable_gradient q).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable
        (.of_forall fun y ↦ hq'M _)).smul (1 - l)
  have hkw (y : F) :
      (p y * q (z - y)) • (l • (p y)⁻¹ • ∇ p y + (1 - l) • (q (z - y))⁻¹ • ∇ q (z - y)) =
        l • q (z - y) • ∇ p y + (1 - l) • p y • ∇ q (z - y) := by
    have := (hp0 y).ne'
    have := (hq0 (z - y)).ne'
    simp only [smul_add, smul_smul]
    match_scalars <;> field_simp
  have h := ofReal_norm_integral_smul_sq_div_le_lintegral (μ := volume)
    (k := fun y ↦ p y * q (z - y))
    (w := fun y ↦ l • (p y)⁻¹ • ∇ p y + (1 - l) • (q (z - y))⁻¹ • ∇ q (z - y))
    (.of_forall fun y ↦ (mul_pos (hp0 y) (hq0 _)).le)
  simp only [hkw] at h
  rw [integral_add hi1 hi2, integral_smul, integral_smul,
    ← hqi.gradient_convolution_mul_eq_integral_left hpd hpM hp'M,
    ← hpi.gradient_convolution_mul_eq_integral_right hqd hqM hq'M, ← add_smul, add_sub_cancel,
    one_smul, ← convolution_mul] at h
  exact h

/-- **Second moment of a mixture of independent scores.** For independent `X ∼ p` and `Y ∼ q`
with positive densities, `q` differentiable,
`𝔼‖λ ∇ log p(X) + (1 - λ) ∇ log q(Y)‖² = λ² J(p) + (1 - λ)² J(q)`, written with the inner
integral in the Fisher form of
`Differentiable.lintegral_norm_smul_add_smul_gradient_sq_div`. -/
private theorem lintegral_lintegral_norm_smul_add_smul_gradient_sq_div {p q : F → ℝ}
    (hpm : Measurable p) (hp0 : ∀ y, 0 < p y) (hp1 : ∫⁻ y, ENNReal.ofReal (p y) = 1)
    (hqd : Differentiable ℝ q) (hq0 : ∀ y, 0 < q y) (hq1 : ∫⁻ y, ENNReal.ofReal (q y) = 1)
    (l : ℝ) :
    ∫⁻ y, ∫⁻ y', ENNReal.ofReal (p y) *
      ENNReal.ofReal (‖q y' • l • (p y)⁻¹ • ∇ p y + (1 - l) • ∇ q y'‖ ^ 2 / q y') =
        ENNReal.ofReal (l ^ 2) * locationFisherInformation p +
          ENNReal.ofReal ((1 - l) ^ 2) * locationFisherInformation q := by
  have hqi : Integrable q := (lintegral_ofReal_ne_top_iff_integrable
    hqd.continuous.aestronglyMeasurable (.of_forall fun y ↦ (hq0 y).le)).1
    (hq1 ▸ ENNReal.one_ne_top)
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    hqd.lintegral_norm_smul_add_smul_gradient_sq_div (fun y ↦ (hq0 y).le) hqi, hq1, mul_one,
    mul_add]
  rw [lintegral_add_right _ (hpm.ennreal_ofReal.mul_const _),
    lintegral_mul_const _ hpm.ennreal_ofReal, hp1, one_mul, locationFisherInformation_def p,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  refine lintegral_congr fun y ↦ ?_
  have := (hp0 y).ne'
  rw [← ENNReal.ofReal_mul (hp0 y).le, ← ENNReal.ofReal_mul (sq_nonneg l)]
  congr 1
  simp only [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hp0 y), mul_pow, sq_abs]
  field_simp

/-- **Stam's weighted Fisher information inequality.** Let `p` and `q` be positive `C¹`
probability densities on a finite-dimensional real inner product space, bounded and with bounded
gradients. Then the density `p ⋆ q` of the sum of independent `X ∼ p` and `Y ∼ q` satisfies
`J(p ⋆ q) ≤ λ² J(p) + (1 - λ)² J(q)` for every real `λ`. -/
theorem locationFisherInformation_convolution_le {p q : F → ℝ} {Mp Mp' Mq Mq' : ℝ}
    (hp0 : ∀ y, 0 < p y) (hq0 : ∀ y, 0 < q y) (hp1 : ∫⁻ y, ENNReal.ofReal (p y) = 1)
    (hq1 : ∫⁻ y, ENNReal.ofReal (q y) = 1) (hpd : ContDiff ℝ 1 p) (hqd : ContDiff ℝ 1 q)
    (hpM : ∀ y, |p y| ≤ Mp) (hp'M : ∀ y, ‖∇ p y‖ ≤ Mp') (hqM : ∀ y, |q y| ≤ Mq)
    (hq'M : ∀ y, ‖∇ q y‖ ≤ Mq') (l : ℝ) :
    locationFisherInformation (p ⋆[mul ℝ ℝ] q) ≤
      ENNReal.ofReal (l ^ 2) * locationFisherInformation p +
        ENNReal.ofReal ((1 - l) ^ 2) * locationFisherInformation q := by
  have hpi : Integrable p := (lintegral_ofReal_ne_top_iff_integrable
    hpd.continuous.aestronglyMeasurable (.of_forall fun y ↦ (hp0 y).le)).1
    (hp1 ▸ ENNReal.one_ne_top)
  have hqi : Integrable q := (lintegral_ofReal_ne_top_iff_integrable
    hqd.continuous.aestronglyMeasurable (.of_forall fun y ↦ (hq0 y).le)).1
    (hq1 ▸ ENNReal.one_ne_top)
  -- `G y y' = p(y) q(y') ‖λ ∇ log p(y) + (1 - λ) ∇ log q(y')‖²`, written in Fisher form in `y'`.
  set G : F → F → ℝ≥0∞ := fun y y' ↦ ENNReal.ofReal (p y) *
    ENNReal.ofReal (‖q y' • l • (p y)⁻¹ • ∇ p y + (1 - l) • ∇ q y'‖ ^ 2 / q y') with hG_def
  have hGm : Measurable (Function.uncurry G) := by
    have := hpd.continuous.measurable
    have := hqd.continuous.measurable
    have := measurable_gradient p
    have := measurable_gradient q
    simp only [hG_def, Function.uncurry_def]
    fun_prop
  have hpt (z : F) :
      ENNReal.ofReal (‖∇ (p ⋆[mul ℝ ℝ] q) z‖ ^ 2 / (p ⋆[mul ℝ ℝ] q) z) ≤ ∫⁻ y, G y (z - y) := by
    refine (ofReal_norm_gradient_convolution_sq_div_le hp0 hq0 hpi hqi hpd hqd hpM hp'M hqM hq'M
      l z).trans_eq (lintegral_congr fun y ↦ ?_)
    have hq' := (hq0 (z - y)).ne'
    have hv : q (z - y) • (l • (p y)⁻¹ • ∇ p y + (1 - l) • (q (z - y))⁻¹ • ∇ q (z - y)) =
        q (z - y) • l • (p y)⁻¹ • ∇ p y + (1 - l) • ∇ q (z - y) := by
      rw [smul_add, smul_comm (q (z - y)) (1 - l), smul_smul (q (z - y)) (q (z - y))⁻¹,
        mul_inv_cancel₀ hq', one_smul]
    simp only [hG_def]
    rw [← hv, norm_smul_sq_div, ← ENNReal.ofReal_mul (hp0 y).le, mul_assoc]
  calc locationFisherInformation (p ⋆[mul ℝ ℝ] q)
      = ∫⁻ z, ENNReal.ofReal (‖∇ (p ⋆[mul ℝ ℝ] q) z‖ ^ 2 / (p ⋆[mul ℝ ℝ] q) z) :=
        locationFisherInformation_def _
    _ ≤ ∫⁻ z, ∫⁻ y, G y (z - y) := lintegral_mono hpt
    _ = ∫⁻ y, ∫⁻ z, G y (z - y) :=
        lintegral_lintegral_swap (hGm.comp (measurable_snd.prodMk
          (measurable_fst.sub measurable_snd))).aemeasurable
    _ = ∫⁻ y, ∫⁻ y', G y y' := lintegral_congr fun y ↦ lintegral_sub_right_eq_self (G y) y
    _ = ENNReal.ofReal (l ^ 2) * locationFisherInformation p +
          ENNReal.ofReal ((1 - l) ^ 2) * locationFisherInformation q :=
        lintegral_lintegral_norm_smul_add_smul_gradient_sq_div hpd.continuous.measurable hp0 hp1
          (hqd.differentiable (by simp)) hq0 hq1 l

/-- **Stam's weighted Fisher information inequality for smoothed laws.** Let `μ`, `ν` be laws on
`EuclideanSpace ℝ ι`, `c` a signal level and `s, u > 0`, and let `p`, `q`, `r` be the densities of
`c • X + √s • Z₁`, `c • Y + √u • Z₂` and their sum `c • (X + Y) + √(s + u) • Z`, for independent
`X ∼ μ`, `Y ∼ ν` and standard Gaussian noises. Then for every real `λ`,
`J(r) ≤ λ² J(p) + (1 - λ)² J(q)`. No moment is assumed. -/
theorem locationFisherInformation_smoothedDensity_conv_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ ν : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c s u : ℝ} (hs : 0 < s) (hu : 0 < u) (l : ℝ) :
    locationFisherInformation (smoothedDensity (μ ∗ ν) c √(s + u)) ≤
      ENNReal.ofReal (l ^ 2) * locationFisherInformation (smoothedDensity μ c √s) +
        ENNReal.ofReal ((1 - l) ^ 2) * locationFisherInformation (smoothedDensity ν c √u) := by
  have hs' : √s ≠ 0 := (Real.sqrt_pos.2 hs).ne'
  have hu' : √u ≠ 0 := (Real.sqrt_pos.2 hu).ne'
  obtain ⟨Cp, hCp⟩ := exists_bound_smoothedDensity (μ₀ := μ) (c := c) hs'
  obtain ⟨Cq, hCq⟩ := exists_bound_smoothedDensity (μ₀ := ν) (c := c) hu'
  rw [smoothedDensity_conv_eq_convolution hs hu]
  exact locationFisherInformation_convolution_le (smoothedDensity_pos hs')
    (smoothedDensity_pos hu') (by rw [lintegral_ofReal_smoothedDensity hs', measure_univ])
    (by rw [lintegral_ofReal_smoothedDensity hu', measure_univ])
    ((contDiff_smoothedDensity hs').of_le (by simp))
    ((contDiff_smoothedDensity hu').of_le (by simp))
    (fun y ↦ (hCp y).1) (fun y ↦ (hCp y).2) (fun y ↦ (hCq y).1) (fun y ↦ (hCq y).2) l

end TauCeti
