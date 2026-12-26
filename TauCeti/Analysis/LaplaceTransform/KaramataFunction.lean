/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CompletelyMonotone.Laplace.Tauberian
import TauCeti.Analysis.Asymptotics.Integration
import TauCeti.MeasureTheory.Integral.IntervalIntegral.NNReal

/-!
# Karamata's Tauberian theorem for functions

Let `g ≥ 0` almost everywhere on `(0, ∞)`, with `e^{-xt} g(t)` integrable on `(0, ∞)` for every
`x > 0`, and let `F(x) = ∫₀^∞ e^{-xt} g(t) dt`. Karamata's theorem says that, for `ρ > -1` and
`L` slowly varying, `F(x) / (x ^ (-ρ) L(1/x)) → c` as `x → 0+` if and only if
`∫₀^t g / (t ^ ρ L(t)) → c / Γ(1 + ρ)` as `t → ∞`. It is the measure form
`TauCeti.tendsto_laplaceTransform_div_iff` for the measure `g(t) dt` on `ℝ≥0`, whose mass function
is `x ↦ ∫₀^x g`.

The *Cesàro form* follows for `g(t) = t ^ β f(t)`: if `f ≥ 0` is integrable on `[0, 1]`,
`β > -1`, the integrals below converge absolutely for `x > 0`, and
`x ^ (β + 1) / Γ(β + 1) ∫₀^∞ e^{-xt} t ^ β f(t) dt → c` as `x → 0+`, then the Cesàro means
`T⁻¹ ∫₀^T f` tend to `c`. Karamata's theorem gives `∫₀^t u ^ β f(u) du ∼ c t ^ (β + 1) / (β + 1)`,
and an integration by parts against `u ^ (-β)` passes to `∫₀^T f`. Positivity cannot be dropped:
`f(t) = 1 + t sin t` has `x ∫₀^∞ e^{-xt} f(t) dt → 1`, but its Cesàro means diverge.

## Main results

* `TauCeti.IsRegularlyVarying.tendsto_integral_exp_neg_inv_mul_mul_div_iff`: Karamata's theorem
  for functions, for a regularly varying comparison function `G` of index `ρ > -1`:
  `F(1/x) / G(x) → c` if and only if `∫₀^x g / G(x) → c / Γ(1 + ρ)`, as `x → ∞`.
* `TauCeti.tendsto_integral_exp_neg_mul_mul_div_iff`: Karamata's theorem for functions, with
  `x ^ (-ρ) L(1/x)` as `x → 0+` and `t ^ ρ L(t)` as `t → ∞`, `L` slowly varying.
* `TauCeti.tendsto_average_of_tendsto_rpow_mul_integral_exp_neg_mul`: the Cesàro form.

## References

* W. Arendt, C. J. K. Batty, M. Hieber, F. Neubrander, *Vector-valued Laplace Transforms and Cauchy
  Problems*, 2nd ed., Birkhäuser, 2011, Theorem 4.2.8, p. 251 (scalar case, constant `L`).
* D. V. Widder, *The Laplace Transform*, Princeton University Press, 1941, Chapter V, Theorem 4.3,
  p. 192 (constant `L`).
-/

public section

open Filter MeasureTheory Real Set Topology
open scoped ENNReal NNReal

namespace TauCeti

/-! ### The measure `g(t) dt` on `ℝ≥0` -/

section DensityMeasure

variable {g : ℝ → ℝ}

/-- The measure `g(t) dt` on `ℝ≥0`, with the negative part of `g` cut off. -/
private noncomputable def densityMeasure (g : ℝ → ℝ) : Measure ℝ≥0 :=
  nnvolume.withDensity fun p ↦ ((g p).toNNReal : ℝ≥0∞)

/-- Integrability of `e^{-t} g(t)` on `(0, ∞)` makes the density of `densityMeasure g`
almost everywhere measurable. -/
private theorem aemeasurable_toNNReal_of_integrableOn
    (hint : IntegrableOn (fun t ↦ exp (-(1 * t)) * g t) (Ioi 0)) :
    AEMeasurable (fun p : ℝ≥0 ↦ (g p).toNNReal) nnvolume := by
  have h := (integrable_nnvolume_comp_coe_iff.mpr hint).aestronglyMeasurable.aemeasurable
  have he : Measurable fun p : ℝ≥0 ↦ exp (1 * (p : ℝ)) := by fun_prop
  refine ((he.aemeasurable.mul h).congr (.of_forall fun p ↦ ?_)).real_toNNReal
  simp only [Pi.mul_apply, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]

/-- Integrals against `densityMeasure g` are integrals against `g(t) dt` on `(0, ∞)`. -/
private theorem integral_densityMeasure (hg : 0 ≤ᵐ[volume.restrict (Ioi 0)] g)
    (hm : AEMeasurable (fun p : ℝ≥0 ↦ (g p).toNNReal) nnvolume) (φ : ℝ → ℝ) :
    ∫ p, φ p ∂densityMeasure g = ∫ t in Ioi 0, φ t * g t := by
  rw [densityMeasure, integral_withDensity_eq_integral_smul₀ hm,
    integral_nnvolume_comp_coe (fun t ↦ (g t).toNNReal • φ t)]
  refine integral_congr_ae (hg.mono fun t ht ↦ ?_)
  simp only [NNReal.smul_def, smul_eq_mul, coe_toNNReal _ ht, mul_comm]

/-- The Laplace transform of `densityMeasure g` is that of `g`. -/
private theorem laplaceTransform_densityMeasure (hg : 0 ≤ᵐ[volume.restrict (Ioi 0)] g)
    (hint : ∀ x > 0, IntegrableOn (fun t ↦ exp (-(x * t)) * g t) (Ioi 0)) (x : ℝ) :
    laplaceTransform (densityMeasure g) x = ∫ t in Ioi 0, exp (-(x * t)) * g t := by
  rw [laplaceTransform_apply]
  exact integral_densityMeasure hg (aemeasurable_toNNReal_of_integrableOn (hint 1 one_pos))
    fun t ↦ exp (-(x * t))

/-- The exponential kernel is integrable against `densityMeasure g` at every positive
parameter. -/
private theorem integrable_exp_neg_mul_densityMeasure
    (hint : ∀ x > 0, IntegrableOn (fun t ↦ exp (-(x * t)) * g t) (Ioi 0)) :
    ∀ x > (0 : ℝ), Integrable (fun p : ℝ≥0 ↦ exp (-(x * p))) (densityMeasure g) := by
  intro x hx
  rw [densityMeasure, integrable_withDensity_iff_integrable_smul₀
    (aemeasurable_toNNReal_of_integrableOn (hint 1 one_pos)),
    integrable_nnvolume_comp_coe_iff (f := fun t ↦ (g t).toNNReal • exp (-(x * t)))]
  -- The density is the positive part of `g`, and `e^{-xt} g(t)⁺ = (e^{-xt} g(t))⁺`.
  refine (hint x hx).pos_part.congr (.of_forall fun t ↦ ?_)
  dsimp only
  rw [NNReal.smul_def, smul_eq_mul, coe_toNNReal', max_mul_of_nonneg _ _ (exp_pos _).le, zero_mul,
    mul_comm]

/-- The mass function of `densityMeasure g` is the primitive `x ↦ ∫₀^x g` on `[0, ∞)`. -/
private theorem massFunction_densityMeasure (hg : 0 ≤ᵐ[volume.restrict (Ioi 0)] g)
    (hint : ∀ x > 0, IntegrableOn (fun t ↦ exp (-(x * t)) * g t) (Ioi 0)) {x : ℝ} (hx : 0 ≤ x) :
    massFunction (densityMeasure g) x = ∫ t in (0 : ℝ)..x, g t := by
  have hm := aemeasurable_toNNReal_of_integrableOn (hint 1 one_pos)
  lift x to ℝ≥0 using hx
  rw [massFunction_coe, ← mul_one (Measure.real _ _), ← smul_eq_mul, ← setIntegral_const,
    densityMeasure, setIntegral_withDensity_eq_setIntegral_smul₀ hm.restrict _ measurableSet_Iic,
    setIntegral_Iic_nnvolume_comp_coe (fun t ↦ (g t).toNNReal • (1 : ℝ)),
    intervalIntegral.integral_of_le x.coe_nonneg, intervalIntegral.integral_of_le x.coe_nonneg]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hg] with t ht
  simp only [NNReal.smul_def, smul_eq_mul, mul_one, coe_toNNReal _ ht]

end DensityMeasure

/-! ### Karamata's theorem for functions -/

variable {g : ℝ → ℝ} {ρ c : ℝ}

/-- **Karamata's Tauberian theorem for functions.** Let `g ≥ 0` almost everywhere on `(0, ∞)`,
with `e^{-xt} g(t)` integrable on `(0, ∞)` for every `x > 0`, and let `G` be regularly varying with
index `ρ > -1`. Then, for every real `c`, `∫₀^∞ e^{-t/x} g(t) dt / G x → c` if and only if
`∫₀^x g / G x → c / Γ(1 + ρ)`, as `x → ∞`. -/
theorem IsRegularlyVarying.tendsto_integral_exp_neg_inv_mul_mul_div_iff {G : ℝ → ℝ}
    (hG : IsRegularlyVarying ρ G) (hρ : -1 < ρ) (hg : 0 ≤ᵐ[volume.restrict (Ioi 0)] g)
    (hint : ∀ x > 0, IntegrableOn (fun t ↦ exp (-(x * t)) * g t) (Ioi 0)) :
    Tendsto (fun x ↦ (∫ t in Ioi 0, exp (-(x⁻¹ * t)) * g t) / G x) atTop (𝓝 c) ↔
      Tendsto (fun x ↦ (∫ t in (0 : ℝ)..x, g t) / G x) atTop (𝓝 (c / Gamma (1 + ρ))) := by
  have h := hG.tendsto_laplaceTransform_inv_div_iff hρ
    (integrable_exp_neg_mul_densityMeasure hint) (c := c)
  simp only [laplaceTransform_densityMeasure hg hint] at h
  rw [h]
  refine tendsto_congr' ((eventually_ge_atTop 0).mono fun x hx ↦ ?_)
  simp only [massFunction_densityMeasure hg hint hx]

/-- **Karamata's Tauberian theorem for functions**, as `x → 0+` in the Laplace transform and
`t → ∞` in the primitive. Let `g ≥ 0` almost everywhere on `(0, ∞)`, with `e^{-xt} g(t)`
integrable on `(0, ∞)` for every `x > 0`, let `ρ > -1`, and let `L` be slowly varying, that is,
regularly varying with index `0`. Then, for every real `c`,
`∫₀^∞ e^{-xt} g(t) dt / (x ^ (-ρ) L(1/x)) → c` as `x → 0+` if and only if
`∫₀^t g / (t ^ ρ L(t)) → c / Γ(1 + ρ)` as `t → ∞`. Measurability of `L` is not needed. -/
theorem tendsto_integral_exp_neg_mul_mul_div_iff (hg : 0 ≤ᵐ[volume.restrict (Ioi 0)] g)
    (hint : ∀ x > 0, IntegrableOn (fun t ↦ exp (-(x * t)) * g t) (Ioi 0)) (hρ : -1 < ρ)
    {L : ℝ → ℝ} (hL : IsRegularlyVarying 0 L) :
    Tendsto (fun x ↦ (∫ t in Ioi 0, exp (-(x * t)) * g t) / (x ^ (-ρ) * L x⁻¹)) (𝓝[>] 0)
        (𝓝 c) ↔
      Tendsto (fun t ↦ (∫ u in (0 : ℝ)..t, g u) / (t ^ ρ * L t)) atTop
        (𝓝 (c / Gamma (1 + ρ))) := by
  have h := tendsto_laplaceTransform_div_iff (integrable_exp_neg_mul_densityMeasure hint) hρ hL
    (c := c)
  simp only [laplaceTransform_densityMeasure hg hint] at h
  rw [h]
  refine tendsto_congr' ((eventually_ge_atTop 0).mono fun x hx ↦ ?_)
  simp only [massFunction_densityMeasure hg hint hx]

/-! ### The Cesàro form -/

/-- **Karamata's theorem in Cesàro form.** Let `f ≥ 0` almost everywhere on `(0, ∞)` be
integrable on `[0, 1]`, let `β > -1`, and let `e^{-xt} t ^ β f(t)` be integrable on `(0, ∞)` for
every `x > 0`. If `x ^ (β + 1) / Γ(β + 1) ∫₀^∞ e^{-xt} t ^ β f(t) dt → c` as `x → 0+`, then the
Cesàro means `T⁻¹ ∫₀^T f` tend to `c` as `T → ∞`. -/
theorem tendsto_average_of_tendsto_rpow_mul_integral_exp_neg_mul {f : ℝ → ℝ} {β : ℝ}
    (hf : 0 ≤ᵐ[volume.restrict (Ioi 0)] f) (hf₀ : IntervalIntegrable f volume 0 1) (hβ : -1 < β)
    (hint : ∀ x > 0, IntegrableOn (fun t ↦ exp (-(x * t)) * (t ^ β * f t)) (Ioi 0))
    (h : Tendsto (fun x ↦ x ^ (β + 1) / Gamma (β + 1) *
      ∫ t in Ioi 0, exp (-(x * t)) * (t ^ β * f t)) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun T ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, f t) atTop (𝓝 c) := by
  have hβ1 : 0 < β + 1 := by linarith
  have hΓ := (Gamma_pos_of_pos hβ1).ne'
  have hg : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun t ↦ t ^ β * f t := by
    filter_upwards [hf, ae_restrict_mem measurableSet_Ioi] with t ht ht0
    exact mul_nonneg (rpow_nonneg (le_of_lt ht0) _) ht
  -- Karamata's theorem for `g(t) = t ^ β f(t)` with `ρ = β + 1` and `L = 1`.
  have hK := (tendsto_integral_exp_neg_mul_mul_div_iff hg hint (by linarith : -1 < β + 1)
    (isRegularlyVarying_const one_pos) (c := c * Gamma (β + 1))).mp ?_
  · rw [add_comm 1, Gamma_add_one hβ1.ne', mul_div_mul_right c _ hΓ] at hK
    simp only [mul_one] at hK
    have hg₀ : IntervalIntegrable (fun t ↦ t ^ β * f t) volume 0 1 := by
      have hi : IntegrableOn (fun t ↦ exp (-(1 * t)) * (t ^ β * f t)) (Icc 0 1) :=
        (integrableOn_Icc_iff_integrableOn_Ioc).mpr ((hint 1 one_pos).mono_set Ioc_subset_Ioi_self)
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
        ((hi.continuousOn_mul (g := fun t ↦ exp (1 * t)) (by fun_prop) isCompact_Icc).congr_fun
          (fun t _ ↦ ?_) measurableSet_Icc)
      simp only [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
    simpa only [mul_div_cancel₀ c hβ1.ne'] using
      tendsto_average_of_tendsto_intervalIntegral_rpow_mul_div hf₀ hg₀ hK
  · refine (h.mul_const (Gamma (β + 1))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [mul_one, rpow_neg hx.le, div_inv_eq_mul]
    field_simp

end TauCeti
