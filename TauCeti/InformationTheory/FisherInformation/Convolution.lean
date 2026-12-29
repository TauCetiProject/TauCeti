/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.FisherInformation.SmoothedDensity

import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Gradient.Convolution
import TauCeti.Analysis.Calculus.Gradient.LocalExtr
import TauCeti.Analysis.Calculus.MeanValue.Lipschitz
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Measure.Haar.Average

/-!
# Stam's inequality for the Fisher information of a sum

Let `X` and `Y` be independent with differentiable densities `p` and `q` on a finite-dimensional
real inner product space, both with bounded gradients. Their sum has the density
`r = p ⋆ q`. This file proves **Stam's weighted Fisher information inequality**

`J(r) ≤ θ² J(p) + (1 - θ)² J(q)`

for every real `θ`, with `J` the location Fisher information `∫⁻ ‖∇f‖² / f`. No moment of `p` or
`q` is needed. Taking `θ = 0` shows that adding an independent variable does not increase the
Fisher information. Optimizing over `θ` (`θ = J(q) / (J(p) + J(q))` when both are positive and
finite, `θ = 0` or `θ = 1` otherwise) gives **Stam's inequality** `1 / J(p) + 1 / J(q) ≤ 1 / J(r)`
in `[0, ∞]`.

The main application is to Gaussian smoothing. Let `X` and `Y` have laws `μ` and `ν` on
`EuclideanSpace ℝ ι`, let `c` be a signal level and `s, u > 0`. Then `c • X + √s • Z₁` and
`c • Y + √u • Z₂`, with independent standard Gaussian noises, have the positive smooth densities
`p = smoothedDensity μ c √s` and `q = smoothedDensity ν c √u`, and their sum, which has the law of
`c • (X + Y) + √(s + u) • Z`, has the density `r = smoothedDensity (μ ∗ ν) c √(s + u) = p ⋆ q`
(`TauCeti.Probability.smoothedDensity_conv_eq_convolution`). These densities satisfy the
hypotheses above for any laws `μ` and `ν`, so both inequalities hold for them at every signal
level. In positive dimension `J(p)` and `J(q)` are positive and finite, and Stam's inequality
`1 / J(p) + 1 / J(q) ≤ 1 / J(r)` is the step from which the entropy power inequality is obtained
by integrating along the heat flow.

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
  `J(p ⋆ q) ≤ θ² J(p) + (1 - θ)² J(q)` for differentiable probability densities with bounded
  gradients.
* `TauCeti.inv_locationFisherInformation_add_inv_le_inv_convolution`: Stam's inequality
  `1 / J(p) + 1 / J(q) ≤ 1 / J(p ⋆ q)` in `[0, ∞]` for the same densities.
* `TauCeti.locationFisherInformation_smoothedDensity_conv_le`: the weighted inequality for
  Gaussian-smoothed laws at every signal level, `J(r) ≤ θ² J(p) + (1 - θ)² J(q)`.
* `TauCeti.locationFisherInformation_smoothedDensity_conv_map_sqrt_le`: for `0 ≤ l ≤ 1`, the
  smoothed law of `√l X + √(1 - l) Y` has Fisher information at most `l J(p) + (1 - l) J(q)`, with
  `p` and `q` smoothed at the same time.
* `TauCeti.inv_locationFisherInformation_smoothedDensity_add_le`: Stam's inequality
  `1 / J(p) + 1 / J(q) ≤ 1 / J(r)` in `[0, ∞]` for Gaussian-smoothed laws at every signal level.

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

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [MeasureSpace F] [FiniteDimensional ℝ F] [BorelSpace F] [(volume : Measure F).IsAddHaarMeasure]

/-- **Blachman's pointwise bound.** At each point `z`, the convolution `r = p ⋆ q` satisfies
`‖∇r(z)‖² / r(z) ≤ ∫ p(y) q(z - y) ‖θ ∇ log p(y) + (1 - θ) ∇ log q(z - y)‖² dy`: the score
`∇ log r(z)` is the mean of `θ ∇ log p(y) + (1 - θ) ∇ log q(z - y)` against the weight
`p(y) q(z - y)` of mass `r(z)`, so this is the Cauchy–Schwarz inequality. -/
private theorem ofReal_norm_gradient_convolution_sq_div_le {p q : F → ℝ} {Mp Mp' Mq Mq' : ℝ}
    (hp0 : ∀ y, 0 ≤ p y) (hq0 : ∀ y, 0 ≤ q y) (hpi : Integrable p) (hqi : Integrable q)
    (hpd : Differentiable ℝ p) (hqd : Differentiable ℝ q) (hpM : ∀ y, |p y| ≤ Mp)
    (hp'M : ∀ y, ‖∇ p y‖ ≤ Mp') (hqM : ∀ y, |q y| ≤ Mq) (hq'M : ∀ y, ‖∇ q y‖ ≤ Mq') (θ : ℝ)
    (z : F) :
    ENNReal.ofReal (‖∇ (p ⋆[mul ℝ ℝ] q) z‖ ^ 2 / (p ⋆[mul ℝ ℝ] q) z) ≤
      ∫⁻ y, ENNReal.ofReal (p y * q (z - y) *
        ‖θ • (p y)⁻¹ • ∇ p y + (1 - θ) • (q (z - y))⁻¹ • ∇ q (z - y)‖ ^ 2) := by
  -- At a zero of `p` or `q` the gradient vanishes, since a zero of a nonnegative function is a
  -- minimum.
  have hkw (y : F) :
      (p y * q (z - y)) • (θ • (p y)⁻¹ • ∇ p y + (1 - θ) • (q (z - y))⁻¹ • ∇ q (z - y)) =
        θ • q (z - y) • ∇ p y + (1 - θ) • p y • ∇ q (z - y) := by
    rcases (hp0 y).eq_or_lt with hp | hp
    · simp [← hp, IsLocalMin.gradient_eq_zero (.of_forall fun x ↦ hp ▸ hp0 x)]
    rcases (hq0 (z - y)).eq_or_lt with hq | hq
    · simp [← hq, IsLocalMin.gradient_eq_zero (.of_forall fun x ↦ hq ▸ hq0 x)]
    have := hp.ne'
    have := hq.ne'
    simp only [smul_add, smul_smul]
    match_scalars <;> field_simp
  have h := ofReal_norm_integral_smul_sq_div_le_lintegral (μ := volume)
    (k := fun y ↦ p y * q (z - y))
    (w := fun y ↦ θ • (p y)⁻¹ • ∇ p y + (1 - θ) • (q (z - y))⁻¹ • ∇ q (z - y))
    (.of_forall fun y ↦ mul_nonneg (hp0 y) (hq0 _))
  simp only [hkw] at h
  rwa [← hpi.gradient_convolution_mul_eq_integral_smul_add_smul hqi hpd hqd hpM hp'M hqM hq'M,
    ← convolution_mul] at h

/-- **Second moment of a mixture of independent scores.** For independent `X ∼ p` and `Y ∼ q`
with nonnegative densities, `q` differentiable,
`𝔼‖θ ∇ log p(X) + (1 - θ) ∇ log q(Y)‖² = θ² J(p) + (1 - θ)² J(q)`, written with the inner
integral in the Fisher form of
`Differentiable.lintegral_norm_smul_add_smul_gradient_sq_div`. -/
private theorem lintegral_lintegral_norm_smul_add_smul_gradient_sq_div {p q : F → ℝ}
    (hpm : Measurable p) (hp0 : ∀ y, 0 ≤ p y) (hp1 : ∫⁻ y, ENNReal.ofReal (p y) = 1)
    (hqd : Differentiable ℝ q) (hq0 : ∀ y, 0 ≤ q y) (hq1 : ∫⁻ y, ENNReal.ofReal (q y) = 1)
    (θ : ℝ) :
    ∫⁻ y, ∫⁻ y', ENNReal.ofReal (p y) *
      ENNReal.ofReal (‖q y' • θ • (p y)⁻¹ • ∇ p y + (1 - θ) • ∇ q y'‖ ^ 2 / q y') =
        ENNReal.ofReal (θ ^ 2) * locationFisherInformation p +
          ENNReal.ofReal ((1 - θ) ^ 2) * locationFisherInformation q := by
  have hqi : Integrable q := (lintegral_ofReal_ne_top_iff_integrable
    hqd.continuous.aestronglyMeasurable (.of_forall hq0)).1 (hq1 ▸ ENNReal.one_ne_top)
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    hqd.lintegral_norm_smul_add_smul_gradient_sq_div hq0 hqi, hq1, mul_one,
    mul_add]
  rw [lintegral_add_right _ (hpm.ennreal_ofReal.mul_const _),
    lintegral_mul_const _ hpm.ennreal_ofReal, hp1, one_mul, locationFisherInformation_def p,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  refine lintegral_congr fun y ↦ ?_
  rw [← ENNReal.ofReal_mul (hp0 y), ← ENNReal.ofReal_mul (sq_nonneg θ)]
  congr 1
  rcases (hp0 y).eq_or_lt with hp | hp
  · simp [← hp, IsLocalMin.gradient_eq_zero (.of_forall fun x ↦ hp ▸ hp0 x)]
  have := hp.ne'
  simp only [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hp, mul_pow, sq_abs]
  field_simp

/-- An integrable differentiable function with bounded gradient is bounded, being Lipschitz
(`LipschitzWith.norm_le_of_integrable`). -/
private theorem exists_abs_le_of_integrable {p : F → ℝ} {C : ℝ} (hpi : Integrable p)
    (hpd : Differentiable ℝ p) (hC : ∀ y, ‖∇ p y‖ ≤ C) : ∃ M, ∀ y, |p y| ≤ M := by
  have hL := lipschitzWith_of_norm_fderiv_le hpd fun y ↦
    (norm_gradient_eq_norm_fderiv p y).symm.trans_le (hC y)
  exact ⟨_, fun y ↦ (Real.norm_eq_abs _).symm.trans_le (hL.norm_le_of_integrable hpi y)⟩

/-- **Stam's weighted Fisher information inequality.** Let `p` and `q` be differentiable
probability densities on a finite-dimensional real inner product space, with bounded gradients.
Then the density `p ⋆ q` of the sum of independent `X ∼ p` and `Y ∼ q` satisfies
`J(p ⋆ q) ≤ θ² J(p) + (1 - θ)² J(q)` for every real `θ`. -/
theorem locationFisherInformation_convolution_le {p q : F → ℝ} {Mp' Mq' : ℝ}
    (hp0 : ∀ y, 0 ≤ p y) (hq0 : ∀ y, 0 ≤ q y) (hp1 : ∫⁻ y, ENNReal.ofReal (p y) = 1)
    (hq1 : ∫⁻ y, ENNReal.ofReal (q y) = 1) (hpd : Differentiable ℝ p)
    (hqd : Differentiable ℝ q) (hp'M : ∀ y, ‖∇ p y‖ ≤ Mp') (hq'M : ∀ y, ‖∇ q y‖ ≤ Mq') (θ : ℝ) :
    locationFisherInformation (p ⋆[mul ℝ ℝ] q) ≤
      ENNReal.ofReal (θ ^ 2) * locationFisherInformation p +
        ENNReal.ofReal ((1 - θ) ^ 2) * locationFisherInformation q := by
  have hpi : Integrable p := (lintegral_ofReal_ne_top_iff_integrable
    hpd.continuous.aestronglyMeasurable (.of_forall hp0)).1 (hp1 ▸ ENNReal.one_ne_top)
  have hqi : Integrable q := (lintegral_ofReal_ne_top_iff_integrable
    hqd.continuous.aestronglyMeasurable (.of_forall hq0)).1 (hq1 ▸ ENNReal.one_ne_top)
  obtain ⟨Mp, hpM⟩ := exists_abs_le_of_integrable hpi hpd hp'M
  obtain ⟨Mq, hqM⟩ := exists_abs_le_of_integrable hqi hqd hq'M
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
    have hv : q (z - y) • (θ • (p y)⁻¹ • ∇ p y + (1 - θ) • (q (z - y))⁻¹ • ∇ q (z - y)) =
        q (z - y) • θ • (p y)⁻¹ • ∇ p y + (1 - θ) • ∇ q (z - y) := by
      rcases (hq0 (z - y)).eq_or_lt with hq | hq
      · simp [← hq, IsLocalMin.gradient_eq_zero (.of_forall fun x ↦ hq ▸ hq0 x)]
      rw [smul_add, smul_comm (q (z - y)) (1 - θ), smul_smul (q (z - y)) (q (z - y))⁻¹,
        mul_inv_cancel₀ hq.ne', one_smul]
    simp only [hG_def]
    rw [← hv, norm_smul_sq_div, ← ENNReal.ofReal_mul (hp0 y), mul_assoc]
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
          hqd hq0 hq1 θ

/-- Optimizing a weighted bound over the weight: if `R ≤ θ² A + (1 - θ)² B` in `[0, ∞]` for every
real `θ`, then `1 / A + 1 / B ≤ 1 / R`. The weights `θ = 0` and `θ = 1` handle a zero or infinite
`A` or `B`; otherwise `θ = B / (A + B)` gives `R ≤ A B / (A + B)`. -/
private theorem inv_add_inv_le_inv_of_forall_le {A B R : ℝ≥0∞}
    (h : ∀ θ : ℝ, R ≤ ENNReal.ofReal (θ ^ 2) * A + ENNReal.ofReal ((1 - θ) ^ 2) * B) :
    A⁻¹ + B⁻¹ ≤ R⁻¹ := by
  have h0 : R ≤ B := by simpa using h 0
  have h1 : R ≤ A := by simpa using h 1
  rcases eq_or_ne A 0 with rfl | hA0
  · simp [nonpos_iff_eq_zero.1 h1]
  rcases eq_or_ne B 0 with rfl | hB0
  · simp [nonpos_iff_eq_zero.1 h0]
  rcases eq_or_ne A ⊤ with rfl | hAt
  · simpa using ENNReal.inv_le_inv.2 h0
  rcases eq_or_ne B ⊤ with rfl | hBt
  · simpa using ENNReal.inv_le_inv.2 h1
  obtain ⟨a, ha, rfl⟩ : ∃ a : ℝ, 0 < a ∧ A = ENNReal.ofReal a :=
    ⟨_, ENNReal.toReal_pos hA0 hAt, (ENNReal.ofReal_toReal hAt).symm⟩
  obtain ⟨b, hb, rfl⟩ : ∃ b : ℝ, 0 < b ∧ B = ENNReal.ofReal b :=
    ⟨_, ENNReal.toReal_pos hB0 hBt, (ENNReal.ofReal_toReal hBt).symm⟩
  have hθ := h (b / (a + b))
  have hval : ENNReal.ofReal ((b / (a + b)) ^ 2) * ENNReal.ofReal a +
      ENNReal.ofReal ((1 - b / (a + b)) ^ 2) * ENNReal.ofReal b =
        ENNReal.ofReal (a * b / (a + b)) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  rw [hval] at hθ
  rw [← ENNReal.ofReal_inv_of_pos ha, ← ENNReal.ofReal_inv_of_pos hb,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine le_of_eq_of_le ?_ (ENNReal.inv_le_inv.2 hθ)
  rw [← ENNReal.ofReal_inv_of_pos (by positivity)]
  congr 1
  field_simp
  ring

/-- **Stam's inequality.** Under the hypotheses of
`TauCeti.locationFisherInformation_convolution_le`, the Fisher informations of `p`, `q` and of
the density `p ⋆ q` of the sum satisfy `1 / J(p) + 1 / J(q) ≤ 1 / J(p ⋆ q)` in `[0, ∞]`. -/
theorem inv_locationFisherInformation_add_inv_le_inv_convolution {p q : F → ℝ} {Mp' Mq' : ℝ}
    (hp0 : ∀ y, 0 ≤ p y) (hq0 : ∀ y, 0 ≤ q y) (hp1 : ∫⁻ y, ENNReal.ofReal (p y) = 1)
    (hq1 : ∫⁻ y, ENNReal.ofReal (q y) = 1) (hpd : Differentiable ℝ p)
    (hqd : Differentiable ℝ q) (hp'M : ∀ y, ‖∇ p y‖ ≤ Mp') (hq'M : ∀ y, ‖∇ q y‖ ≤ Mq') :
    (locationFisherInformation p)⁻¹ + (locationFisherInformation q)⁻¹ ≤
      (locationFisherInformation (p ⋆[mul ℝ ℝ] q))⁻¹ :=
  inv_add_inv_le_inv_of_forall_le
    (locationFisherInformation_convolution_le hp0 hq0 hp1 hq1 hpd hqd hp'M hq'M)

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
  obtain ⟨-, Cp, -, hCp⟩ := exists_bound_smoothedDensity μ c √s
  obtain ⟨-, Cq, -, hCq⟩ := exists_bound_smoothedDensity ν c √u
  rw [smoothedDensity_conv_eq_convolution hs hu]
  exact locationFisherInformation_convolution_le (smoothedDensity_nonneg _ _ _)
    (smoothedDensity_nonneg _ _ _) (by rw [lintegral_ofReal_smoothedDensity hs', measure_univ])
    (by rw [lintegral_ofReal_smoothedDensity hu', measure_univ])
    ((contDiff_smoothedDensity hs').differentiable (by simp))
    ((contDiff_smoothedDensity hu').differentiable (by simp))
    (fun y ↦ (norm_gradient_eq_norm_fderiv _ _).trans_le (hCp y))
    (fun y ↦ (norm_gradient_eq_norm_fderiv _ _).trans_le (hCq y)) θ

/-- **Stam's inequality for a rescaled sum.** For `0 ≤ l ≤ 1` the Fisher information of the
smoothed law of `√l X + √(1 - l) Y` is at most the average `l J(p) + (1 - l) J(q)` of the Fisher
informations of the smoothed laws `p` of `X` and `q` of `Y` at the same time `t > 0`
(Rioul, Proposition 3, (17c)). -/
theorem locationFisherInformation_smoothedDensity_conv_map_sqrt_le {l t : ℝ} (hl₀ : 0 ≤ l)
    (hl₁ : l ≤ 1) (ht : 0 < t) :
    locationFisherInformation
        (smoothedDensity ((μ.map (√l • ·)) ∗ (ν.map (√(1 - l) • ·))) 1 √t) ≤
      ENNReal.ofReal l * locationFisherInformation (smoothedDensity μ 1 √t) +
        ENNReal.ofReal (1 - l) * locationFisherInformation (smoothedDensity ν 1 √t) := by
  rcases hl₀.eq_or_lt with rfl | hl₀
  · simp
  rcases hl₁.eq_or_lt with rfl | hl₁
  · simp
  have hl₁' : 0 < 1 - l := sub_pos.2 hl₁
  -- Rescaling `μ` by `√a` turns the time `t` into `a t` and divides the Fisher information by `a`.
  have hJ (ρ : Measure (EuclideanSpace ℝ ι)) {a : ℝ} (ha : 0 < a) :
      ENNReal.ofReal (a ^ 2) *
          locationFisherInformation (smoothedDensity (ρ.map (√a • ·)) 1 √(a * t)) =
        ENNReal.ofReal a * locationFisherInformation (smoothedDensity ρ 1 √t) := by
    rw [Real.sqrt_mul ha.le, locationFisherInformation_smoothedDensity_map_smul ρ
      (Real.sqrt_ne_zero'.2 ha) (Real.sqrt_ne_zero'.2 ht), Real.sq_sqrt ha.le, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    field_simp
  have h := locationFisherInformation_smoothedDensity_conv_le (μ := μ.map (√l • ·))
    (ν := ν.map (√(1 - l) • ·)) (c := 1) (mul_pos hl₀ ht) (mul_pos hl₁' ht) l
  rwa [hJ μ hl₀, hJ ν hl₁', ← add_mul, add_sub_cancel, one_mul] at h

/-- **Stam's inequality for smoothed laws.** Let `μ`, `ν` be probability measures, `c` a signal
level and `s, u > 0`, and let `p`, `q`, `r` be the densities of `c • X + √s • Z₁`,
`c • Y + √u • Z₂` and their sum `c • (X + Y) + √(s + u) • Z`. Then

`1 / J(p) + 1 / J(q) ≤ 1 / J(r)`

in `[0, ∞]`. In positive dimension the three Fisher informations are positive and finite; in
dimension `0` they vanish and both sides are `∞`. -/
theorem inv_locationFisherInformation_smoothedDensity_add_le {c : ℝ} (hs : 0 < s) (hu : 0 < u) :
    (locationFisherInformation (smoothedDensity μ c √s))⁻¹ +
        (locationFisherInformation (smoothedDensity ν c √u))⁻¹ ≤
      (locationFisherInformation (smoothedDensity (μ ∗ ν) c √(s + u)))⁻¹ :=
  inv_add_inv_le_inv_of_forall_le (locationFisherInformation_smoothedDensity_conv_le hs hu)

end Smoothed

end TauCeti
