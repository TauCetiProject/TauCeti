/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.FisherInformation.Basic
public import TauCeti.Probability.DenoisingDiffusion.SmoothedDensity

import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Function.L2Space.Integral

/-!
# The Fisher information of a sum of independent smoothed variables

Let `X` and `Y` be independent with laws `μ` and `ν` on `EuclideanSpace ℝ ι`, let `s, u > 0`, and
smooth them by independent Gaussian noise: `X_s = X + √s • Z₁` and `Y_u = Y + √u • Z₂` have the
positive smooth densities `p = smoothedDensity μ 1 √s` and `q = smoothedDensity ν 1 √u`, and their
sum, which has the law of `X + Y + √(s + u) • Z`, has the density
`r = smoothedDensity (μ ∗ ν) 1 √(s + u) = p ⋆ q`. This file proves **Stam's weighted Fisher
information inequality**

`J(r) ≤ λ² J(p) + (1 - λ)² J(q)`

for every real `λ`, with `J` the location Fisher information `∫⁻ ‖∇f‖² / f`. No moment of `μ` or
`ν` is needed.

The proof is Blachman's. Differentiating `r = p ⋆ q` on either factor gives
`∇r(z) = ∫ q(z - y) ∇p(y) dy = ∫ p(y) ∇q(z - y) dy`, so for each `z`

`∇r(z) = ∫ p(y) q(z - y) (λ ∇ log p(y) + (1 - λ) ∇ log q(z - y)) dy`,

the score of the sum is the conditional mean of `λ ∇ log p(X_s) + (1 - λ) ∇ log q(Y_u)` given
`X_s + Y_u = z`. By the Cauchy–Schwarz inequality against the weight `p(y) q(z - y)`, of total mass
`r(z)`, `‖∇r(z)‖² / r(z)` is at most
`∫ p(y) q(z - y) ‖λ ∇ log p(y) + (1 - λ) ∇ log q(z - y)‖² dy`. Integrating in `z` and substituting
`y' = z - y` turns the right side into the second moment of `λ ∇ log p(X_s) + (1 - λ) ∇ log q(Y_u)`
for independent `X_s`, `Y_u`. Its cross term vanishes because a score has mean zero
(`TauCeti.integral_gradient_eq_zero_of_locationFisherInformation_ne_top`), which leaves
`λ² J(p) + (1 - λ)² J(q)`.

## Main results

* `TauCeti.locationFisherInformation_smoothedDensity_conv_le`: Stam's weighted inequality
  `J(r) ≤ λ² J(p) + (1 - λ)² J(q)`.

## References

* N. M. Blachman, *The convolution inequality for entropy powers*, IEEE Trans. Inform. Theory
  **11** (1965), 267–271.
* O. Rioul, *Information theoretic proofs of entropy power inequalities*, IEEE Trans. Inform.
  Theory **57** (2011), 33–55, arXiv:0704.1751v2, Proposition 3, (17c), p. 8, and §II-C, p. 12–13.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Gradient RealInnerProductSpace

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Blachman's pointwise bound.** At each point `z`, the density `r = p ⋆ q` of the sum satisfies
`‖∇r(z)‖² / r(z) ≤ ∫ p(y) q(z - y) ‖λ ∇ log p(y) + (1 - λ) ∇ log q(z - y)‖² dy`: the score
`∇ log r(z)` is the mean of `λ ∇ log p(y) + (1 - λ) ∇ log q(z - y)` against the weight
`p(y) q(z - y)` of mass `r(z)`, so this is the Cauchy–Schwarz inequality. -/
private theorem ofReal_norm_gradient_sq_div_le_of_smoothedDensity_conv
    (μ ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s u : ℝ} (hs : 0 < s) (hu : 0 < u) {p q r : EuclideanSpace ℝ ι → ℝ}
    (hp : smoothedDensity μ 1 √s = p) (hq : smoothedDensity ν 1 √u = q)
    (hr : smoothedDensity (μ ∗ ν) 1 √(s + u) = r) (l : ℝ) (z : EuclideanSpace ℝ ι) :
    ENNReal.ofReal (‖∇ r z‖ ^ 2 / r z) ≤ ∫⁻ y, ENNReal.ofReal (p y * q (z - y) *
      ‖l • (p y)⁻¹ • ∇ p y + (1 - l) • (q (z - y))⁻¹ • ∇ q (z - y)‖ ^ 2) := by
  have hs' : √s ≠ 0 := (Real.sqrt_pos.2 hs).ne'
  have hu' : √u ≠ 0 := (Real.sqrt_pos.2 hu).ne'
  have hp0 : ∀ y, 0 < p y := hp ▸ smoothedDensity_pos hs'
  have hq0 : ∀ y, 0 < q y := hq ▸ smoothedDensity_pos hu'
  have hpm : Measurable p := hp ▸ measurable_smoothedDensity _ _ _
  have hqm : Measurable (fun y ↦ q (z - y)) :=
    (hq ▸ measurable_smoothedDensity _ _ _ : Measurable q).comp (measurable_const.sub measurable_id)
  obtain ⟨Cp, hCp⟩ := hp ▸ exists_bound_smoothedDensity (μ₀ := μ) (c := 1) hs'
  obtain ⟨Cq, hCq⟩ := hq ▸ exists_bound_smoothedDensity (μ₀ := ν) (c := 1) hu'
  have hpi : Integrable p := hp ▸ integrable_smoothedDensity hs'
  have hi1 : Integrable fun y ↦ q (z - y) • ∇ p y :=
    (((hq ▸ integrable_smoothedDensity hu' : Integrable q).comp_sub_left z).mul_const Cp).mono'
      (hqm.smul (measurable_gradient p)).aestronglyMeasurable (.of_forall fun y ↦ by
        change ‖q (z - y) • ∇ p y‖ ≤ _
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hq0 _)]
        exact mul_le_mul_of_nonneg_left (hCp y).2 (hq0 _).le)
  have hi2 : Integrable fun y ↦ p y • ∇ q (z - y) :=
    (hpi.mul_const Cq).mono' (hpm.smul ((measurable_gradient q).comp
      (measurable_const.sub measurable_id))).aestronglyMeasurable (.of_forall fun y ↦ by
        change ‖p y • ∇ q (z - y)‖ ≤ _
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hp0 _)]
        exact mul_le_mul_of_nonneg_left (hCq _).2 (hp0 _).le)
  have hi1' : Integrable fun y ↦ l • q (z - y) • ∇ p y := hi1.smul l
  have hi2' : Integrable fun y ↦ (1 - l) • p y • ∇ q (z - y) := hi2.smul (1 - l)
  have hkw (y : EuclideanSpace ℝ ι) :
      (p y * q (z - y)) • (l • (p y)⁻¹ • ∇ p y + (1 - l) • (q (z - y))⁻¹ • ∇ q (z - y)) =
        l • q (z - y) • ∇ p y + (1 - l) • p y • ∇ q (z - y) := by
    have := (hp0 y).ne'
    have := (hq0 (z - y)).ne'
    simp only [smul_add, smul_smul]
    match_scalars <;> field_simp
  have hk : ∫ y, p y * q (z - y) = r z := by
    rw [← hp, ← hq, ← hr, smoothedDensity_conv_eq_convolution μ ν hs hu, convolution_def]
    rfl
  have hki : Integrable fun y ↦ p y * q (z - y) := hpi.mul_bdd hqm.aestronglyMeasurable
    (.of_forall fun y ↦ (Real.norm_eq_abs _).trans_le (hCq (z - y)).1)
  have h := ofReal_norm_integral_smul_sq_div_le_lintegral
    (w := fun y ↦ l • (p y)⁻¹ • ∇ p y + (1 - l) • (q (z - y))⁻¹ • ∇ q (z - y))
    (fun y ↦ (mul_pos (hp0 y) (hq0 _)).le) hki (by simp only [hkw]; exact hi1'.add hi2')
    (by rw [hk, ← hr]; exact smoothedDensity_pos (Real.sqrt_pos.2 (add_pos hs hu)).ne' z)
  simp only [hkw] at h
  have hgl := gradient_smoothedDensity_conv_eq_integral_left μ ν hs hu z
  have hgr := gradient_smoothedDensity_conv_eq_integral_right μ ν hs hu z
  rw [hp, hq, hr] at hgl hgr
  rw [integral_add hi1' hi2', integral_smul, integral_smul, ← hgl, ← hgr, ← add_smul,
    add_sub_cancel, one_smul, hk] at h
  exact h

/-- **Second moment of a mixture of independent scores.** For independent `X ∼ p` and `Y ∼ q`
with positive densities, `𝔼‖λ ∇ log p(X) + (1 - λ) ∇ log q(Y)‖² = λ² J(p) + (1 - λ)² J(q)`,
written with the inner integral in the Fisher form of
`TauCeti.lintegral_norm_smul_add_smul_gradient_sq_div`. -/
private theorem lintegral_lintegral_norm_smul_add_smul_gradient_sq_div {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [MeasureSpace F]
    [FiniteDimensional ℝ F] [BorelSpace F] [(volume : Measure F).IsAddHaarMeasure] {p q : F → ℝ}
    (hpm : Measurable p) (hp0 : ∀ y, 0 < p y) (hp1 : ∫⁻ y, ENNReal.ofReal (p y) = 1)
    (hqd : Differentiable ℝ q) (hq0 : ∀ y, 0 < q y) (hqi : Integrable q)
    (hq1 : ∫⁻ y, ENNReal.ofReal (q y) = 1) (l : ℝ) :
    ∫⁻ y, ∫⁻ y', ENNReal.ofReal (p y) *
      ENNReal.ofReal (‖q y' • l • (p y)⁻¹ • ∇ p y + (1 - l) • ∇ q y'‖ ^ 2 / q y') =
        ENNReal.ofReal (l ^ 2) * locationFisherInformation p +
          ENNReal.ofReal ((1 - l) ^ 2) * locationFisherInformation q := by
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_norm_smul_add_smul_gradient_sq_div hqd hq0 hqi, hq1, mul_one, mul_add]
  rw [lintegral_add_right _ (hpm.ennreal_ofReal.mul_const _),
    lintegral_mul_const _ hpm.ennreal_ofReal, hp1, one_mul, locationFisherInformation_def p,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  refine lintegral_congr fun y ↦ ?_
  have := (hp0 y).ne'
  rw [← ENNReal.ofReal_mul (hp0 y).le, ← ENNReal.ofReal_mul (sq_nonneg l), norm_smul,
    norm_smul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hp0 y), mul_pow,
    mul_pow, sq_abs]
  congr 1
  field_simp

/-- **Stam's weighted Fisher information inequality for smoothed laws.** Let `μ`, `ν` be laws on
`EuclideanSpace ℝ ι` and `s, u > 0`, and let `p`, `q`, `r` be the densities of `X + √s • Z₁`,
`Y + √u • Z₂` and their sum `X + Y + √(s + u) • Z`, for independent `X ∼ μ`, `Y ∼ ν` and standard
Gaussian noises. Then for every real `λ`, `J(r) ≤ λ² J(p) + (1 - λ)² J(q)`. No moment is
assumed. -/
theorem locationFisherInformation_smoothedDensity_conv_le (μ ν : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s u : ℝ} (hs : 0 < s) (hu : 0 < u)
    (l : ℝ) :
    locationFisherInformation (smoothedDensity (μ ∗ ν) 1 √(s + u)) ≤
      ENNReal.ofReal (l ^ 2) * locationFisherInformation (smoothedDensity μ 1 √s) +
        ENNReal.ofReal ((1 - l) ^ 2) * locationFisherInformation (smoothedDensity ν 1 √u) := by
  set p := smoothedDensity μ 1 √s with hp_def
  set q := smoothedDensity ν 1 √u with hq_def
  set r := smoothedDensity (μ ∗ ν) 1 √(s + u)
  have hs' : √s ≠ 0 := (Real.sqrt_pos.2 hs).ne'
  have hu' : √u ≠ 0 := (Real.sqrt_pos.2 hu).ne'
  have hp0 : ∀ y, 0 < p y := smoothedDensity_pos hs'
  have hq0 : ∀ y, 0 < q y := smoothedDensity_pos hu'
  have hpm : Measurable p := measurable_smoothedDensity _ _ _
  have hqm : Measurable q := measurable_smoothedDensity _ _ _
  have hp1 : ∫⁻ y, ENNReal.ofReal (p y) = 1 := by
    rw [hp_def, lintegral_ofReal_smoothedDensity hs', measure_univ]
  have hq1 : ∫⁻ y, ENNReal.ofReal (q y) = 1 := by
    rw [hq_def, lintegral_ofReal_smoothedDensity hu', measure_univ]
  -- `G y y' = p(y) q(y') ‖λ ∇ log p(y) + (1 - λ) ∇ log q(y')‖²`, written in Fisher form in `y'`.
  set G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ≥0∞ := fun y y' ↦ ENNReal.ofReal (p y) *
    ENNReal.ofReal (‖q y' • l • (p y)⁻¹ • ∇ p y + (1 - l) • ∇ q y'‖ ^ 2 / q y') with hG_def
  have hGm : Measurable (Function.uncurry G) := by
    have := measurable_gradient p
    have := measurable_gradient q
    simp only [hG_def, Function.uncurry_def]
    fun_prop
  have hpt (z : EuclideanSpace ℝ ι) :
      ENNReal.ofReal (‖∇ r z‖ ^ 2 / r z) ≤ ∫⁻ y, G y (z - y) := by
    refine (ofReal_norm_gradient_sq_div_le_of_smoothedDensity_conv μ ν hs hu rfl rfl rfl l
      z).trans_eq (lintegral_congr fun y ↦ ?_)
    have hq' := (hq0 (z - y)).ne'
    have hv : q (z - y) • (l • (p y)⁻¹ • ∇ p y + (1 - l) • (q (z - y))⁻¹ • ∇ q (z - y)) =
        q (z - y) • l • (p y)⁻¹ • ∇ p y + (1 - l) • ∇ q (z - y) := by
      rw [smul_add, smul_comm (q (z - y)) (1 - l), smul_smul (q (z - y)) (q (z - y))⁻¹,
        mul_inv_cancel₀ hq', one_smul]
    simp only [hG_def]
    rw [← hv, ← ENNReal.ofReal_mul (hp0 y).le, norm_smul, Real.norm_eq_abs,
      abs_of_pos (hq0 (z - y)), mul_pow, mul_assoc (p y), sq (q (z - y)), mul_assoc (q (z - y)),
      mul_div_cancel_left₀ _ hq']
  calc locationFisherInformation r = ∫⁻ z, ENNReal.ofReal (‖∇ r z‖ ^ 2 / r z) :=
        locationFisherInformation_def r
    _ ≤ ∫⁻ z, ∫⁻ y, G y (z - y) := lintegral_mono hpt
    _ = ∫⁻ y, ∫⁻ z, G y (z - y) :=
        lintegral_lintegral_swap (hGm.comp (measurable_snd.prodMk
          (measurable_fst.sub measurable_snd))).aemeasurable
    _ = ∫⁻ y, ∫⁻ y', G y y' := lintegral_congr fun y ↦ lintegral_sub_right_eq_self (G y) y
    _ = ENNReal.ofReal (l ^ 2) * locationFisherInformation p +
          ENNReal.ofReal ((1 - l) ^ 2) * locationFisherInformation q :=
        lintegral_lintegral_norm_smul_add_smul_gradient_sq_div hpm hp0 hp1
          ((contDiff_smoothedDensity hu').differentiable (by simp)) hq0
          (integrable_smoothedDensity hu') hq1 l

end TauCeti
