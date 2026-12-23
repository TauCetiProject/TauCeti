/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.FisherInformation.SmoothedDensity

import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Gradient.Convolution
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Stam's inequality for the Fisher information of a sum

Let `X` and `Y` be independent with positive `C¹` densities `p` and `q` on a finite-dimensional
real inner product space, both bounded with bounded gradients. Their sum has the density
`r = p ⋆ q`. This file proves **Stam's weighted Fisher information inequality**

`J(r) ≤ θ² J(p) + (1 - θ)² J(q)`

for every real `θ`, with `J` the location Fisher information `∫⁻ ‖∇f‖² / f`. No moment of `p` or
`q` is needed. Taking `θ = 0` shows that adding an independent variable does not increase the
Fisher information.

The main application is to Gaussian smoothing. Let `X` and `Y` have laws `μ` and `ν` on
`EuclideanSpace ℝ ι`, let `c` be a signal level and `s, u > 0`. Then `c • X + √s • Z₁` and
`c • Y + √u • Z₂`, with independent standard Gaussian noises, have the positive smooth densities
`p = smoothedDensity μ c √s` and `q = smoothedDensity ν c √u`, and their sum, which has the law of
`c • (X + Y) + √(s + u) • Z`, has the density `r = smoothedDensity (μ ∗ ν) c √(s + u) = p ⋆ q`
(`TauCeti.Probability.smoothedDensity_conv_eq_convolution`). These densities satisfy the
hypotheses above for any laws `μ` and `ν`. In positive dimension `J(p)` and `J(q)` are positive
and finite, and the choice `θ = J(q) / (J(p) + J(q))` gives Stam's inequality
`1 / J(p) + 1 / J(q) ≤ 1 / J(r)`, the step from which the entropy power inequality is obtained by
integrating along the heat flow.

The proof is Blachman's. Differentiating `r = p ⋆ q` on either factor gives
`∇r(z) = ∫ q(z - y) ∇p(y) dy = ∫ p(y) ∇q(z - y) dy`, so for each `z`

`∇r(z) = ∫ p(y) q(z - y) (θ ∇ log p(y) + (1 - θ) ∇ log q(z - y)) dy`,

the score of the sum is the conditional mean of `θ ∇ log p(X) + (1 - θ) ∇ log q(Y)` given
`X + Y = z`. By the Cauchy–Schwarz inequality against the weight `p(y) q(z - y)`, of total mass
`r(z)`, `‖∇r(z)‖² / r(z)` is at most
`∫ p(y) q(z - y) ‖θ ∇ log p(y) + (1 - θ) ∇ log q(z - y)‖² dy`. Integrating in `z` and substituting
`y' = z - y` turns the right side into the second moment of `θ ∇ log p(X) + (1 - θ) ∇ log q(Y)`
for independent `X`, `Y`. Its cross term vanishes because a score has mean zero
(`Differentiable.integral_gradient_eq_zero_of_integrable`), which leaves
`θ² J(p) + (1 - θ)² J(q)`.

## Main results

* `TauCeti.locationFisherInformation_convolution_le`: Stam's weighted inequality
  `J(p ⋆ q) ≤ θ² J(p) + (1 - θ)² J(q)` for positive bounded `C¹` probability densities with
  bounded gradients.
* `TauCeti.locationFisherInformation_smoothedDensity_conv_le`: its form for Gaussian-smoothed
  laws, `J(r) ≤ θ² J(p) + (1 - θ)² J(q)`.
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

open ContinuousLinearMap MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Convolution ENNReal Gradient RealInnerProductSpace

namespace TauCeti

section General

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [MeasureSpace F] [FiniteDimensional ℝ F] [BorelSpace F] [(volume : Measure F).IsAddHaarMeasure]

/-- **Blachman's pointwise bound.** At each point `z`, the convolution `r = p ⋆ q` satisfies
`‖∇r(z)‖² / r(z) ≤ ∫ p(y) q(z - y) ‖θ ∇ log p(y) + (1 - θ) ∇ log q(z - y)‖² dy`: the score
`∇ log r(z)` is the mean of `θ ∇ log p(y) + (1 - θ) ∇ log q(z - y)` against the weight
`p(y) q(z - y)` of mass `r(z)`, so this is the Cauchy–Schwarz inequality. -/
private theorem ofReal_norm_gradient_convolution_sq_div_le {p q : F → ℝ} {Mp Mp' Mq Mq' : ℝ}
    (hp0 : ∀ y, 0 < p y) (hq0 : ∀ y, 0 < q y) (hpi : Integrable p) (hqi : Integrable q)
    (hpd : ContDiff ℝ 1 p) (hqd : ContDiff ℝ 1 q) (hpM : ∀ y, |p y| ≤ Mp)
    (hp'M : ∀ y, ‖∇ p y‖ ≤ Mp') (hqM : ∀ y, |q y| ≤ Mq) (hq'M : ∀ y, ‖∇ q y‖ ≤ Mq') (θ : ℝ)
    (z : F) :
    ENNReal.ofReal (‖∇ (p ⋆[mul ℝ ℝ] q) z‖ ^ 2 / (p ⋆[mul ℝ ℝ] q) z) ≤
      ∫⁻ y, ENNReal.ofReal (p y * q (z - y) *
        ‖θ • (p y)⁻¹ • ∇ p y + (1 - θ) • (q (z - y))⁻¹ • ∇ q (z - y)‖ ^ 2) := by
  have hi1 : Integrable fun y ↦ θ • q (z - y) • ∇ p y :=
    ((hqi.comp_sub_left z).smul_bdd Mp' (measurable_gradient p).aestronglyMeasurable
      (.of_forall hp'M)).smul θ
  have hi2 : Integrable fun y ↦ (1 - θ) • p y • ∇ q (z - y) :=
    (hpi.smul_bdd Mq' ((measurable_gradient q).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable
        (.of_forall fun y ↦ hq'M _)).smul (1 - θ)
  have hkw (y : F) :
      (p y * q (z - y)) • (θ • (p y)⁻¹ • ∇ p y + (1 - θ) • (q (z - y))⁻¹ • ∇ q (z - y)) =
        θ • q (z - y) • ∇ p y + (1 - θ) • p y • ∇ q (z - y) := by
    have := (hp0 y).ne'
    have := (hq0 (z - y)).ne'
    simp only [smul_add, smul_smul]
    match_scalars <;> field_simp
  have h := ofReal_norm_integral_smul_sq_div_le_lintegral (μ := volume)
    (k := fun y ↦ p y * q (z - y))
    (w := fun y ↦ θ • (p y)⁻¹ • ∇ p y + (1 - θ) • (q (z - y))⁻¹ • ∇ q (z - y))
    (.of_forall fun y ↦ (mul_pos (hp0 y) (hq0 _)).le)
  simp only [hkw] at h
  rw [integral_add hi1 hi2, integral_smul, integral_smul,
    ← hqi.gradient_convolution_mul_eq_integral_left hpd hpM hp'M,
    ← hpi.gradient_convolution_mul_eq_integral_right hqd hqM hq'M, ← add_smul, add_sub_cancel,
    one_smul, ← convolution_mul] at h
  exact h

/-- **Second moment of a mixture of independent scores.** For independent `X ∼ p` and `Y ∼ q`
with positive densities, `q` differentiable,
`𝔼‖θ ∇ log p(X) + (1 - θ) ∇ log q(Y)‖² = θ² J(p) + (1 - θ)² J(q)`, written with the inner
integral in the Fisher form of
`Differentiable.lintegral_norm_smul_add_smul_gradient_sq_div`. -/
private theorem lintegral_lintegral_norm_smul_add_smul_gradient_sq_div {p q : F → ℝ}
    (hpm : Measurable p) (hp0 : ∀ y, 0 < p y) (hp1 : ∫⁻ y, ENNReal.ofReal (p y) = 1)
    (hqd : Differentiable ℝ q) (hq0 : ∀ y, 0 < q y) (hq1 : ∫⁻ y, ENNReal.ofReal (q y) = 1)
    (θ : ℝ) :
    ∫⁻ y, ∫⁻ y', ENNReal.ofReal (p y) *
      ENNReal.ofReal (‖q y' • θ • (p y)⁻¹ • ∇ p y + (1 - θ) • ∇ q y'‖ ^ 2 / q y') =
        ENNReal.ofReal (θ ^ 2) * locationFisherInformation p +
          ENNReal.ofReal ((1 - θ) ^ 2) * locationFisherInformation q := by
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
  rw [← ENNReal.ofReal_mul (hp0 y).le, ← ENNReal.ofReal_mul (sq_nonneg θ)]
  congr 1
  simp only [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hp0 y), mul_pow, sq_abs]
  field_simp

/-- **Stam's weighted Fisher information inequality.** Let `p` and `q` be positive `C¹`
probability densities on a finite-dimensional real inner product space, bounded and with bounded
gradients. Then the density `p ⋆ q` of the sum of independent `X ∼ p` and `Y ∼ q` satisfies
`J(p ⋆ q) ≤ θ² J(p) + (1 - θ)² J(q)` for every real `θ`. -/
theorem locationFisherInformation_convolution_le {p q : F → ℝ} {Mp Mp' Mq Mq' : ℝ}
    (hp0 : ∀ y, 0 < p y) (hq0 : ∀ y, 0 < q y) (hp1 : ∫⁻ y, ENNReal.ofReal (p y) = 1)
    (hq1 : ∫⁻ y, ENNReal.ofReal (q y) = 1) (hpd : ContDiff ℝ 1 p) (hqd : ContDiff ℝ 1 q)
    (hpM : ∀ y, |p y| ≤ Mp) (hp'M : ∀ y, ‖∇ p y‖ ≤ Mp') (hqM : ∀ y, |q y| ≤ Mq)
    (hq'M : ∀ y, ‖∇ q y‖ ≤ Mq') (θ : ℝ) :
    locationFisherInformation (p ⋆[mul ℝ ℝ] q) ≤
      ENNReal.ofReal (θ ^ 2) * locationFisherInformation p +
        ENNReal.ofReal ((1 - θ) ^ 2) * locationFisherInformation q := by
  have hpi : Integrable p := (lintegral_ofReal_ne_top_iff_integrable
    hpd.continuous.aestronglyMeasurable (.of_forall fun y ↦ (hp0 y).le)).1
    (hp1 ▸ ENNReal.one_ne_top)
  have hqi : Integrable q := (lintegral_ofReal_ne_top_iff_integrable
    hqd.continuous.aestronglyMeasurable (.of_forall fun y ↦ (hq0 y).le)).1
    (hq1 ▸ ENNReal.one_ne_top)
  -- `G y y' = p(y) q(y') ‖θ ∇ log p(y) + (1 - θ) ∇ log q(y')‖²`, written in Fisher form in `y'`.
  set G : F → F → ℝ≥0∞ := fun y y' ↦ ENNReal.ofReal (p y) *
    ENNReal.ofReal (‖q y' • θ • (p y)⁻¹ • ∇ p y + (1 - θ) • ∇ q y'‖ ^ 2 / q y') with hG_def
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
      θ z).trans_eq (lintegral_congr fun y ↦ ?_)
    have hq' := (hq0 (z - y)).ne'
    have hv : q (z - y) • (θ • (p y)⁻¹ • ∇ p y + (1 - θ) • (q (z - y))⁻¹ • ∇ q (z - y)) =
        q (z - y) • θ • (p y)⁻¹ • ∇ p y + (1 - θ) • ∇ q (z - y) := by
      rw [smul_add, smul_comm (q (z - y)) (1 - θ), smul_smul (q (z - y)) (q (z - y))⁻¹,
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
    _ = ENNReal.ofReal (θ ^ 2) * locationFisherInformation p +
          ENNReal.ofReal ((1 - θ) ^ 2) * locationFisherInformation q :=
        lintegral_lintegral_norm_smul_add_smul_gradient_sq_div hpd.continuous.measurable hp0 hp1
          (hqd.differentiable (by simp)) hq0 hq1 θ

end General

/-! ### Gaussian-smoothed laws -/

section Smoothed

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {μ ν : Measure (EuclideanSpace ℝ ι)}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s u : ℝ}

/-- **Stam's weighted Fisher information inequality for smoothed laws.** Let `μ`, `ν` be
probability measures, `c` a signal level and `s, u > 0`, and let `p`, `q`, `r` be the densities of
`c • X + √s • Z₁`, `c • Y + √u • Z₂` and their sum `c • (X + Y) + √(s + u) • Z`, for independent
`X ∼ μ`, `Y ∼ ν` and standard Gaussian noises. Then for every real `θ`,

`J(r) ≤ θ² J(p) + (1 - θ)² J(q)`.

No moment assumption is needed. For `θ = 0` it says that adding an independent variable does not
increase the Fisher information. -/
theorem locationFisherInformation_smoothedDensity_conv_le {c : ℝ} (hs : 0 < s) (hu : 0 < u)
    (θ : ℝ) :
    locationFisherInformation (smoothedDensity (μ ∗ ν) c √(s + u)) ≤
      ENNReal.ofReal (θ ^ 2) * locationFisherInformation (smoothedDensity μ c √s) +
        ENNReal.ofReal ((1 - θ) ^ 2) * locationFisherInformation (smoothedDensity ν c √u) := by
  have hs' : √s ≠ 0 := Real.sqrt_ne_zero'.2 hs
  have hu' : √u ≠ 0 := Real.sqrt_ne_zero'.2 hu
  obtain ⟨Mp, Cp, hMp, hCp⟩ := exists_bound_smoothedDensity μ c √s
  obtain ⟨Mq, Cq, hMq, hCq⟩ := exists_bound_smoothedDensity ν c √u
  rw [smoothedDensity_conv_eq_convolution hs hu]
  exact locationFisherInformation_convolution_le (smoothedDensity_pos hs')
    (smoothedDensity_pos hu') (by rw [lintegral_ofReal_smoothedDensity hs', measure_univ])
    (by rw [lintegral_ofReal_smoothedDensity hu', measure_univ])
    ((contDiff_smoothedDensity hs').of_le (by simp))
    ((contDiff_smoothedDensity hu').of_le (by simp))
    (fun y ↦ (Real.norm_eq_abs _).symm.trans_le (hMp y))
    (fun y ↦ (norm_gradient_eq_norm_fderiv _ _).trans_le (hCp y))
    (fun y ↦ (Real.norm_eq_abs _).symm.trans_le (hMq y))
    (fun y ↦ (norm_gradient_eq_norm_fderiv _ _).trans_le (hCq y)) θ

/-- **Stam's inequality.** Let `μ`, `ν` be probability measures and `s, u > 0`, and let `p`, `q`,
`r` be the densities of `X + √s Z₁`, `Y + √u Z₂` and their sum `(X + Y) + √(s + u) Z`. Then

`1 / J(p) + 1 / J(q) ≤ 1 / J(r)`

in `[0, ∞]`. In positive dimension the three Fisher informations are positive and finite; in
dimension `0` they vanish and both sides are `∞`. -/
theorem inv_locationFisherInformation_smoothedDensity_add_le (hs : 0 < s) (hu : 0 < u) :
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
    -- In positive dimension each Fisher information is a positive real number.
    have hJ (μ₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ₀] {a : ℝ} (ha : a ≠ 0) :
        ∃ A : ℝ, 0 < A ∧ locationFisherInformation (smoothedDensity μ₀ 1 a) = ENNReal.ofReal A :=
      ⟨_, ENNReal.toReal_pos (locationFisherInformation_smoothedDensity_pos ha).ne'
        (locationFisherInformation_smoothedDensity_ne_top ha),
        (ENNReal.ofReal_toReal (locationFisherInformation_smoothedDensity_ne_top ha)).symm⟩
    obtain ⟨A, hA, ha⟩ := hJ μ hs'
    obtain ⟨B, hB, hb⟩ := hJ ν hu'
    -- The weighted inequality with the optimal weight `θ = B / (A + B)`.
    have h := locationFisherInformation_smoothedDensity_conv_le (μ := μ) (ν := ν) (c := 1) hs hu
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

end Smoothed

end TauCeti
