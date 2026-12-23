/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.FisherInformation.SmoothedDensity
public import Mathlib.Analysis.Convolution
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Convolution.Density
import TauCeti.Analysis.Convolution.Derivative
import TauCeti.MeasureTheory.Group.Convolution.LIntegral
import TauCeti.MeasureTheory.Integral.MeanInequalities
import TauCeti.Probability.Distributions.Gaussian.Sum.Multivariate

/-!
# Stam's inequality for the Fisher information of a sum

Let `X` and `Y` be independent with laws `μ` and `ν` on `EuclideanSpace ℝ ι`, and let `Z₁`, `Z₂`
be independent standard Gaussian vectors, independent of `X` and `Y`. For `s, u > 0` the
variables `Y₁ = X + √s Z₁` and `Y₂ = Y + √u Z₂` have the positive smooth densities
`p = smoothedDensity μ 1 √s` and `q = smoothedDensity ν 1 √u`, and their sum
`Y₁ + Y₂ = (X + Y) + √(s + u) Z` has the density `r = smoothedDensity (μ ∗ ν) 1 √(s + u)`.
No moment assumption is made on `μ` or `ν`.

The density of the sum is the convolution `r = p ⋆ q`, and differentiating under the integral
on either factor gives `∇r = p ⋆ ∇q = ∇p ⋆ q`. Hence, for every real `θ`, the score of the sum
is the conditional expectation of `θ ∇ log p(Y₁) + (1 - θ) ∇ log q(Y₂)` given `Y₁ + Y₂`, written
here without conditional expectations as

`∇r(y) = ∫ (θ q(y - t) ∇p(t) + (1 - θ) p(t) ∇q(y - t)) dt`.

The Cauchy–Schwarz inequality against the weight `p(t) q(y - t)`, whose integral is `r(y)`,
bounds `‖∇r(y)‖² / r(y)` pointwise. Integrating in `y`, and using that the score of `Y₂` has mean
zero (`TauCeti.integral_gradient_smoothedDensity`), gives Stam's weighted inequality

`J(r) ≤ θ² J(p) + (1 - θ)² J(q)`

for the location Fisher information `J`. Taking `θ = 0` shows that adding an independent
variable does not increase the Fisher information. In positive dimension `J(p)` and `J(q)` are
positive and finite, and the choice `θ = J(q) / (J(p) + J(q))` gives Stam's inequality
`1 / J(p) + 1 / J(q) ≤ 1 / J(r)`, the step from which the entropy power inequality is obtained by
integrating along the heat flow.

## Main results

* `TauCeti.smoothedDensity_conv_eq_convolution`: the density of the sum is the convolution of the
  densities, `r = p ⋆ q`.
* `TauCeti.gradient_smoothedDensity_conv`: `∇r = p ⋆ ∇q`.
* `TauCeti.gradient_smoothedDensity_conv_eq_integral`: the score of a sum, in the form above.
* `TauCeti.locationFisherInformation_smoothedDensity_conv_le`: Stam's weighted inequality
  `J(r) ≤ θ² J(p) + (1 - θ)² J(q)` for probability measures `μ`, `ν` and every real `θ`.
* `TauCeti.inv_locationFisherInformation_smoothedDensity_add_le`: Stam's inequality
  `1 / J(p) + 1 / J(q) ≤ 1 / J(r)` in `[0, ∞]`.

## References

* A. J. Stam, *Some inequalities satisfied by the quantities of information of Fisher and
  Shannon*, Information and Control **2** (1959), 101–112.
* N. M. Blachman, *The convolution inequality for entropy powers*, IEEE Trans. Inform. Theory
  **11** (1965), 267–271.
* O. Rioul, *Information theoretic proofs of entropy power inequalities*, IEEE Trans. Inform.
  Theory **57** (2011), 33–55, arXiv:0704.1751v2, Proposition 3, (17c), p. 8, and §II-C,
  (32), pp. 12–13.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability InnerProductSpace ContinuousLinearMap
open scoped ENNReal Gradient Convolution RealInnerProductSpace

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The density and the score of a sum -/

section Sum

variable {μ ν : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {s u : ℝ}

/-- The smoothed density of a finite measure at a nonzero noise level is bounded and has bounded
derivative. -/
private theorem exists_norm_smoothedDensity_le (μ₀ : Measure (EuclideanSpace ℝ ι))
    [IsFiniteMeasure μ₀] (hs : s ≠ 0) :
    ∃ M C : ℝ, (∀ y, ‖smoothedDensity μ₀ 1 s y‖ ≤ M) ∧
      ∀ y, ‖fderiv ℝ (smoothedDensity μ₀ 1 s) y‖ ≤ C := by
  obtain ⟨M, C, _, -, -, -, h⟩ := exists_bound_smoothedDensity_Ioc μ₀ hs
  have hs2 : 0 < s ^ 2 := by positivity
  refine ⟨M, C, fun y ↦ (h (by linarith) (by linarith) y).1, fun y ↦ ?_⟩
  rw [← norm_gradient_eq_norm_fderiv]
  exact (h (by linarith) (by linarith) y).2.1

/-- **The density of a sum is the convolution of the densities.** For finite measures `μ`, `ν`
and `s, u > 0`, the density of `(X + Y) + √(s + u) Z` is the convolution of the densities of
`X + √s Z₁` and `Y + √u Z₂`. -/
theorem smoothedDensity_conv_eq_convolution (hs : 0 < s) (hu : 0 < u) :
    smoothedDensity (μ ∗ ν) 1 √(s + u) =
      smoothedDensity μ 1 √s ⋆[mul ℝ ℝ] smoothedDensity ν 1 √u := by
  have hs' : √s ≠ 0 := Real.sqrt_ne_zero'.2 hs
  have hu' : √u ≠ 0 := Real.sqrt_ne_zero'.2 hu
  have hsu' : √(s + u) ≠ 0 := Real.sqrt_ne_zero'.2 (add_pos hs hu)
  have hp := conv_multivariateGaussian_eq_withDensity_smoothedDensity (μ₀ := μ) hs'
  have hq := conv_multivariateGaussian_eq_withDensity_smoothedDensity (μ₀ := ν) hu'
  have hr := conv_multivariateGaussian_eq_withDensity_smoothedDensity (μ₀ := μ ∗ ν) hsu'
  rw [Real.sq_sqrt hs.le] at hp
  rw [Real.sq_sqrt hu.le] at hq
  rw [Real.sq_sqrt (add_pos hs hu).le] at hr
  have hN : multivariateGaussian (0 : EuclideanSpace ℝ ι) (s • 1) ∗
      multivariateGaussian 0 (u • 1) = multivariateGaussian 0 ((s + u) • 1) := by
    rw [multivariateGaussian_conv_multivariateGaussian _ _ (Matrix.PosSemidef.one.smul hs.le)
      (Matrix.PosSemidef.one.smul hu.le), add_zero, add_smul]
  -- The law of `Y₁ + Y₂` is that of `(X + Y) + √(s + u) Z`.
  have hlaw : (μ ∗ multivariateGaussian 0 (s • 1)) ∗ (ν ∗ multivariateGaussian 0 (u • 1)) =
      (μ ∗ ν) ∗ multivariateGaussian 0 ((s + u) • 1) := by
    rw [← hN, Measure.conv_assoc, Measure.conv_assoc, ← Measure.conv_assoc _ ν,
      Measure.conv_comm _ ν, Measure.conv_assoc]
  obtain ⟨M, -, hM, -⟩ := exists_norm_smoothedDensity_le ν hu'
  have hpi := integrable_smoothedDensity (μ₀ := μ) (c := 1) hs'
  have hqc : Continuous (smoothedDensity ν 1 √u) := (contDiff_smoothedDensity hu').continuous
  have hpq : ConvolutionExists (smoothedDensity μ 1 √s) (smoothedDensity ν 1 √u) (mul ℝ ℝ) :=
    convolutionExists_of_integrable_of_ae_norm_le _ hpi hqc.aestronglyMeasurable (.of_forall hM)
  have hpq0 (y) : 0 ≤ (smoothedDensity μ 1 √s ⋆[mul ℝ ℝ] smoothedDensity ν 1 √u) y := by
    rw [convolution_mul]
    exact integral_nonneg fun t ↦ mul_nonneg (smoothedDensity_nonneg _ _ _ _)
      (smoothedDensity_nonneg _ _ _ _)
  have hpqc : Continuous (smoothedDensity μ 1 √s ⋆[mul ℝ ℝ] smoothedDensity ν 1 √u) :=
    BddAbove.continuous_convolution_right_of_integrable _ ⟨M, Set.forall_mem_range.2 hM⟩ hpi hqc
  rw [hp, hq, hr, conv_withDensity_ofReal_eq_withDensity_convolution
    (measurable_smoothedDensity _ _ _) (measurable_smoothedDensity _ _ _)
    (smoothedDensity_nonneg _ _ _) (smoothedDensity_nonneg _ _ _) (.of_forall hpq),
    withDensity_eq_iff_of_sigmaFinite hpqc.measurable.ennreal_ofReal.aemeasurable
      (measurable_smoothedDensity _ _ _).ennreal_ofReal.aemeasurable] at hlaw
  refine ((Continuous.ae_eq_iff_eq volume (contDiff_smoothedDensity hsu').continuous hpqc).1 ?_)
  filter_upwards [hlaw] with y hy
  exact ((ENNReal.ofReal_eq_ofReal_iff (hpq0 y) (smoothedDensity_nonneg _ _ _ y)).1 hy).symm

/-- **The gradient of the density of a sum** is the convolution of one density with the gradient
of the other: `∇r = p ⋆ ∇q`. -/
theorem gradient_smoothedDensity_conv (hs : 0 < s) (hu : 0 < u) (y : EuclideanSpace ℝ ι) :
    ∇ (smoothedDensity (μ ∗ ν) 1 √(s + u)) y =
      ∫ t, smoothedDensity μ 1 √s t • ∇ (smoothedDensity ν 1 √u) (y - t) := by
  have hs' : √s ≠ 0 := Real.sqrt_ne_zero'.2 hs
  have hu' : √u ≠ 0 := Real.sqrt_ne_zero'.2 hu
  obtain ⟨M, C, hM, hC⟩ := exists_norm_smoothedDensity_le ν hu'
  have h := hasFDerivAt_convolution_right_of_integrable_of_bounded (mul ℝ ℝ)
    (integrable_smoothedDensity (μ₀ := μ) (c := 1) hs')
    ((contDiff_smoothedDensity hu').of_le (by simp)) hM hC y
  rw [smoothedDensity_conv_eq_convolution hs hu, gradient, h.fderiv, convolution_def]
  refine ((toDual ℝ _).symm.toContinuousLinearEquiv.integral_comp_comm _).symm.trans
    (integral_congr_ae (.of_forall fun t ↦ ?_))
  have hL (a : ℝ) (B : StrongDual ℝ (EuclideanSpace ℝ ι)) :
      (mul ℝ ℝ).precompR (EuclideanSpace ℝ ι) a B = a • B := by
    ext v
    simp
  simp only [hL, LinearIsometryEquiv.coe_toContinuousLinearEquiv, map_smul, gradient]

/-- **The score of a sum.** For every real `θ`, the gradient of the density `r` of `Y₁ + Y₂` is
`∇r(y) = ∫ (θ q(y - t) ∇p(t) + (1 - θ) p(t) ∇q(y - t)) dt`. Dividing by
`r(y) = ∫ p(t) q(y - t) dt`, this says that the score `∇ log r(Y₁ + Y₂)` is the conditional
expectation of `θ ∇ log p(Y₁) + (1 - θ) ∇ log q(Y₂)` given `Y₁ + Y₂`. -/
theorem gradient_smoothedDensity_conv_eq_integral (hs : 0 < s) (hu : 0 < u) (θ : ℝ)
    (y : EuclideanSpace ℝ ι) :
    ∇ (smoothedDensity (μ ∗ ν) 1 √(s + u)) y =
      ∫ t, θ • (smoothedDensity ν 1 √u (y - t) • ∇ (smoothedDensity μ 1 √s) t) +
        (1 - θ) • (smoothedDensity μ 1 √s t • ∇ (smoothedDensity ν 1 √u) (y - t)) := by
  have hs' : √s ≠ 0 := Real.sqrt_ne_zero'.2 hs
  have hu' : √u ≠ 0 := Real.sqrt_ne_zero'.2 hu
  obtain ⟨M, C, hM, hC⟩ := exists_norm_smoothedDensity_le ν hu'
  have hgC (z) : ‖∇ (smoothedDensity ν 1 √u) z‖ ≤ C :=
    (norm_gradient_eq_norm_fderiv _ _).trans_le (hC z)
  -- `∇r = ∇p ⋆ q`, by the same computation with the roles of `μ` and `ν` exchanged.
  have hB := gradient_smoothedDensity_conv (μ := ν) (ν := μ) hu hs y
  rw [Measure.conv_comm ν μ, add_comm u s, ← integral_sub_left_eq_self _ volume y] at hB
  simp only [sub_sub_cancel] at hB
  have h1 : Integrable fun t ↦
      smoothedDensity ν 1 √u (y - t) • ∇ (smoothedDensity μ 1 √s) t :=
    ((integrable_gradient_smoothedDensity (μ₀ := μ) (c := 1) (s := √s)).norm.const_mul M).mono'
      (((measurable_smoothedDensity _ _ _).comp (measurable_const.sub measurable_id)).smul
        (measurable_gradient _)).aestronglyMeasurable
      (.of_forall fun t ↦ by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))
  have h2 : Integrable fun t ↦
      smoothedDensity μ 1 √s t • ∇ (smoothedDensity ν 1 √u) (y - t) :=
    ((integrable_smoothedDensity (μ₀ := μ) (c := 1) hs').norm.mul_const C).mono'
      ((measurable_smoothedDensity _ _ _).smul
        ((measurable_gradient _).comp (measurable_const.sub measurable_id))).aestronglyMeasurable
      (.of_forall fun t ↦ by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hgC _) (norm_nonneg _))
  rw [integral_add, integral_smul, integral_smul, ← hB, ← gradient_smoothedDensity_conv hs hu y,
    ← add_smul, add_sub_cancel, one_smul]
  exacts [h1.smul θ, h2.smul (1 - θ)]

/-- The pointwise Cauchy–Schwarz step of Stam's inequality: `‖∇r(y)‖² / r(y)` is at most the
integral of `‖θ q(y - t) ∇p(t) + (1 - θ) p(t) ∇q(y - t)‖² / (p(t) q(y - t))` in `t`. -/
private theorem ofReal_norm_gradient_sq_div_le [NeZero μ] [NeZero ν] (hs : 0 < s) (hu : 0 < u)
    (θ : ℝ) (y : EuclideanSpace ℝ ι) :
    ENNReal.ofReal (‖∇ (smoothedDensity (μ ∗ ν) 1 √(s + u)) y‖ ^ 2 /
        smoothedDensity (μ ∗ ν) 1 √(s + u) y) ≤
      ∫⁻ t, ENNReal.ofReal
        (‖θ • (smoothedDensity ν 1 √u (y - t) • ∇ (smoothedDensity μ 1 √s) t) +
            (1 - θ) • (smoothedDensity μ 1 √s t • ∇ (smoothedDensity ν 1 √u) (y - t))‖ ^ 2 /
          (smoothedDensity μ 1 √s t * smoothedDensity ν 1 √u (y - t))) := by
  have hs' : √s ≠ 0 := Real.sqrt_ne_zero'.2 hs
  have hu' : √u ≠ 0 := Real.sqrt_ne_zero'.2 hu
  set p := smoothedDensity μ 1 √s
  set q := smoothedDensity ν 1 √u
  set V : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun t ↦
    θ • (q (y - t) • ∇ p t) + (1 - θ) • (p t • ∇ q (y - t))
  set w : EuclideanSpace ℝ ι → ℝ := fun t ↦ p t * q (y - t) with hw
  have hw0 (t) : 0 < w t := mul_pos (smoothedDensity_pos hs' t) (smoothedDensity_pos hu' _)
  obtain ⟨M, -, hM, -⟩ := exists_norm_smoothedDensity_le ν hu'
  have hwi : Integrable w :=
    ((integrable_smoothedDensity (μ₀ := μ) (c := 1) hs').norm.mul_const M).mono'
      ((measurable_smoothedDensity _ _ _).mul ((measurable_smoothedDensity _ _ _).comp
        (measurable_const.sub measurable_id))).aestronglyMeasurable
      (.of_forall fun t ↦ by
        rw [hw, norm_mul]
        exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _))
  have : NeZero (μ ∗ ν) := ⟨fun h ↦ by
    have h' := Measure.conv_apply_univ μ ν
    rw [h, FunLike.coe_zero, Pi.zero_apply] at h'
    rcases mul_eq_zero.1 h'.symm with h'' | h'' <;>
      exact NeZero.ne _ (Measure.measure_univ_eq_zero.1 h'')⟩
  have hr0 : 0 < smoothedDensity (μ ∗ ν) 1 √(s + u) y :=
    smoothedDensity_pos (Real.sqrt_ne_zero'.2 (add_pos hs hu)) y
  have hr : smoothedDensity (μ ∗ ν) 1 √(s + u) y = ∫ t, w t := by
    rw [smoothedDensity_conv_eq_convolution hs hu, convolution_mul]
  have hCS := sq_lintegral_le (μ := volume) (h := fun t ↦ ‖V t‖ₑ)
    (f := fun t ↦ ENNReal.ofReal (w t)) (g := fun t ↦ ENNReal.ofReal (‖V t‖ ^ 2 / w t))
    hwi.aemeasurable.ennreal_ofReal (by fun_prop) (.of_forall fun t ↦ by
      rw [← ENNReal.ofReal_mul (hw0 t).le, mul_div_cancel₀ _ (hw0 t).ne', ← ofReal_norm,
        ENNReal.ofReal_pow (norm_nonneg _)])
  rw [ENNReal.ofReal_div_of_pos hr0]
  refine ENNReal.div_le_of_le_mul ?_
  calc ENNReal.ofReal (‖∇ (smoothedDensity (μ ∗ ν) 1 √(s + u)) y‖ ^ 2)
      = ‖∫ t, V t‖ₑ ^ 2 := by
        rw [gradient_smoothedDensity_conv_eq_integral hs hu θ y, ← ofReal_norm,
          ENNReal.ofReal_pow (norm_nonneg _)]
    _ ≤ (∫⁻ t, ‖V t‖ₑ) ^ 2 := by
        gcongr
        exact eNorm_integral_le_lintegral_eNorm _
    _ ≤ _ := hCS
    _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hwi (.of_forall fun t ↦ (hw0 t).le), ← hr,
          mul_comm]

omit [IsFiniteMeasure ν] in
/-- The integral in `Y₂ = z` of the bound of the pointwise step, for fixed values `a > 0` of `p`
and `g` of `∇p`: the cross term vanishes because `∫ ∇q = 0`, and `∫ q = 1`. -/
private theorem lintegral_ofReal_norm_smul_add_smul_sq_div [IsProbabilityMeasure ν] (hu : 0 < u)
    (θ : ℝ) {a : ℝ} (ha : 0 < a) (g : EuclideanSpace ℝ ι) :
    ∫⁻ z, ENNReal.ofReal (‖θ • (smoothedDensity ν 1 √u z • g) +
        (1 - θ) • (a • ∇ (smoothedDensity ν 1 √u) z)‖ ^ 2 / (a * smoothedDensity ν 1 √u z)) =
      ENNReal.ofReal (θ ^ 2 * (‖g‖ ^ 2 / a) +
        (1 - θ) ^ 2 * (locationFisherInformation (smoothedDensity ν 1 √u)).toReal * a) := by
  have hu' : √u ≠ 0 := Real.sqrt_ne_zero'.2 hu
  set q := smoothedDensity ν 1 √u
  have hq0 (z) : 0 < q z := smoothedDensity_pos hu' z
  have hjq := integrable_norm_gradient_sq_div_smoothedDensity (μ₀ := ν) (c := 1) (s := √u)
  have hgq := integrable_gradient_smoothedDensity (μ₀ := ν) (c := 1) (s := √u)
  have hjq_int : ∫ z, ‖∇ q z‖ ^ 2 / q z = (locationFisherInformation q).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun z ↦ div_nonneg (sq_nonneg _) (hq0 z).le)
      hjq.aestronglyMeasurable, locationFisherInformation_def]
  have hexp (z) : ‖θ • (q z • g) + (1 - θ) • (a • ∇ q z)‖ ^ 2 / (a * q z) =
      θ ^ 2 * (‖g‖ ^ 2 / a) * q z + (1 - θ) ^ 2 * a * (‖∇ q z‖ ^ 2 / q z) +
        2 * θ * (1 - θ) * ⟪g, ∇ q z⟫ := by
    have := hq0 z
    rw [norm_add_sq_real, norm_smul, norm_smul, norm_smul, norm_smul, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
    simp only [Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp
    ring
  have h1 := (integrable_smoothedDensity (μ₀ := ν) (c := 1) hu').const_mul (θ ^ 2 * (‖g‖ ^ 2 / a))
  have h2 := hjq.const_mul ((1 - θ) ^ 2 * a)
  have h3 := (hgq.const_inner g).const_mul (2 * θ * (1 - θ))
  have hi : Integrable fun z ↦ θ ^ 2 * (‖g‖ ^ 2 / a) * q z +
      (1 - θ) ^ 2 * a * (‖∇ q z‖ ^ 2 / q z) + 2 * θ * (1 - θ) * ⟪g, ∇ q z⟫ :=
    (h1.add h2).add h3
  simp only [hexp]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun z ↦ by
      simp only [Pi.zero_apply]
      rw [← hexp]
      exact div_nonneg (sq_nonneg _) (mul_pos ha (hq0 z)).le),
    integral_add, integral_add, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_inner hgq, integral_gradient_smoothedDensity, inner_zero_right,
    integral_smoothedDensity hu', probReal_univ, hjq_int]
  · ring_nf
  exacts [h1, h2, h1.add h2, h3]

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
/-- **Stam's weighted Fisher information inequality.** Let `μ`, `ν` be probability measures and
`s, u > 0`, and let `p`, `q`, `r` be the densities of `X + √s Z₁`, `Y + √u Z₂` and their sum
`(X + Y) + √(s + u) Z`. Then for every real `θ`,

`J(r) ≤ θ² J(p) + (1 - θ)² J(q)`.

No moment assumption is needed. For `θ = 0` it says that adding an independent variable does not
increase the Fisher information. -/
theorem locationFisherInformation_smoothedDensity_conv_le [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hs : 0 < s) (hu : 0 < u) (θ : ℝ) :
    locationFisherInformation (smoothedDensity (μ ∗ ν) 1 √(s + u)) ≤
      ENNReal.ofReal (θ ^ 2) * locationFisherInformation (smoothedDensity μ 1 √s) +
        ENNReal.ofReal ((1 - θ) ^ 2) * locationFisherInformation (smoothedDensity ν 1 √u) := by
  have hs' : √s ≠ 0 := Real.sqrt_ne_zero'.2 hs
  have hu' : √u ≠ 0 := Real.sqrt_ne_zero'.2 hu
  set p := smoothedDensity μ 1 √s
  set q := smoothedDensity ν 1 √u
  have hp0 (t) : 0 < p t := smoothedDensity_pos hs' t
  have hpm : Measurable p := measurable_smoothedDensity μ 1 √s
  have hqm : Measurable q := measurable_smoothedDensity ν 1 √u
  have hJq : locationFisherInformation q ≠ ⊤ :=
    locationFisherInformation_smoothedDensity_ne_top (μ₀ := ν) (c := 1) hu'
  -- The integrand of the pointwise bound, as a function of `Y₁ = t` and `Y₂ = z`.
  set K : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ≥0∞ := fun t z ↦
    ENNReal.ofReal (‖θ • (q z • ∇ p t) + (1 - θ) • (p t • ∇ q z)‖ ^ 2 / (p t * q z)) with hK_def
  have hK : Measurable (Function.uncurry K) := by
    simp only [hK_def, Function.uncurry_def]
    fun_prop
  -- For fixed `t`, integrating in `z` removes the cross term, since `∫ ∇q = 0` and `∫ q = 1`.
  have hinner (t) : ∫⁻ z, K t z = ENNReal.ofReal (θ ^ 2 * (‖∇ p t‖ ^ 2 / p t) +
      (1 - θ) ^ 2 * (locationFisherInformation q).toReal * p t) :=
    lintegral_ofReal_norm_smul_add_smul_sq_div hu θ (hp0 t) (∇ p t)
  rw [locationFisherInformation_def]
  calc ∫⁻ y, ENNReal.ofReal (‖∇ (smoothedDensity (μ ∗ ν) 1 √(s + u)) y‖ ^ 2 /
        smoothedDensity (μ ∗ ν) 1 √(s + u) y)
      ≤ ∫⁻ y, ∫⁻ t, K t (y - t) :=
        lintegral_mono fun y ↦ ofReal_norm_gradient_sq_div_le hs hu θ y
    _ = ∫⁻ t, ∫⁻ y, K t (y - t) :=
        lintegral_lintegral_swap
          (hK.comp (measurable_snd.prodMk (measurable_fst.sub measurable_snd))).aemeasurable
    _ = ∫⁻ t, ∫⁻ z, K t z := lintegral_congr fun t ↦ lintegral_sub_right_eq_self (K t) t
    _ = ∫⁻ t, (ENNReal.ofReal (θ ^ 2) * ENNReal.ofReal (‖∇ p t‖ ^ 2 / p t) +
          ENNReal.ofReal ((1 - θ) ^ 2) * locationFisherInformation q * ENNReal.ofReal (p t)) :=
        lintegral_congr fun t ↦ by
          have := hp0 t
          rw [hinner, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul
            (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_toReal hJq]
    _ = _ := by
        rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
          lintegral_const_mul _ (by fun_prop), lintegral_ofReal_smoothedDensity hs', measure_univ,
          mul_one, ← locationFisherInformation_def]

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
/-- **Stam's inequality.** Let `μ`, `ν` be probability measures and `s, u > 0`, and let `p`, `q`,
`r` be the densities of `X + √s Z₁`, `Y + √u Z₂` and their sum `(X + Y) + √(s + u) Z`. Then

`1 / J(p) + 1 / J(q) ≤ 1 / J(r)`

in `[0, ∞]`. In positive dimension the three Fisher informations are positive and finite; in
dimension `0` they vanish and both sides are `∞`. -/
theorem inv_locationFisherInformation_smoothedDensity_add_le [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hs : 0 < s) (hu : 0 < u) :
    (locationFisherInformation (smoothedDensity μ 1 √s))⁻¹ +
        (locationFisherInformation (smoothedDensity ν 1 √u))⁻¹ ≤
      (locationFisherInformation (smoothedDensity (μ ∗ ν) 1 √(s + u)))⁻¹ := by
  have hs' : √s ≠ 0 := Real.sqrt_ne_zero'.2 hs
  have hu' : √u ≠ 0 := Real.sqrt_ne_zero'.2 hu
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    have h0 (f : EuclideanSpace ℝ ι → ℝ) : locationFisherInformation f = 0 := by
      have hf (y : EuclideanSpace ℝ ι) : ∇ f y = 0 := Subsingleton.elim _ _
      simp [locationFisherInformation_def, hf]
    simp [h0]
  | inr _ =>
    obtain ⟨A, hA, ha⟩ : ∃ A : ℝ, 0 < A ∧
        locationFisherInformation (smoothedDensity μ 1 √s) = ENNReal.ofReal A :=
      ⟨_, ENNReal.toReal_pos (locationFisherInformation_smoothedDensity_pos hs').ne'
        (locationFisherInformation_smoothedDensity_ne_top hs'),
        (ENNReal.ofReal_toReal (locationFisherInformation_smoothedDensity_ne_top hs')).symm⟩
    obtain ⟨B, hB, hb⟩ : ∃ B : ℝ, 0 < B ∧
        locationFisherInformation (smoothedDensity ν 1 √u) = ENNReal.ofReal B :=
      ⟨_, ENNReal.toReal_pos (locationFisherInformation_smoothedDensity_pos hu').ne'
        (locationFisherInformation_smoothedDensity_ne_top hu'),
        (ENNReal.ofReal_toReal (locationFisherInformation_smoothedDensity_ne_top hu')).symm⟩
    -- The weighted inequality with the optimal weight `θ = B / (A + B)`.
    have h := locationFisherInformation_smoothedDensity_conv_le (μ := μ) (ν := ν) hs hu
      (B / (A + B))
    have hval : ENNReal.ofReal ((B / (A + B)) ^ 2) * ENNReal.ofReal A +
        ENNReal.ofReal ((1 - B / (A + B)) ^ 2) * ENNReal.ofReal B =
          ENNReal.ofReal (A * B / (A + B)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      field_simp
      ring
    rw [ha, hb, hval] at h
    rw [ha, hb, ← ENNReal.ofReal_inv_of_pos hA, ← ENNReal.ofReal_inv_of_pos hB,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine le_of_eq_of_le ?_ (ENNReal.inv_le_inv.2 h)
    rw [← ENNReal.ofReal_inv_of_pos (by positivity)]
    congr 1
    field_simp
    ring

end Sum

end TauCeti
