/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.PrincipalValue.Basic
public import TauCeti.MeasureTheory.Measure.TemperateGrowth
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The Fourier transforms of `1 / (x ± i0)` and `PV(1/x)`

With Mathlib's Fourier transform `𝓕 f(ξ) = ∫ e^{-2πi x ξ} f(x) dx`, the boundary values of
`1 / z` on the real axis have the Fourier transforms

`𝓕 (1 / (x - i0)) = 2πi 1_{ξ < 0}`,   `𝓕 (1 / (x + i0)) = -2πi 1_{ξ > 0}`

(`TemperedDistribution.fourier_invSubI0` and `TemperedDistribution.fourier_invAddI0`), where
`1_{ξ < 0}` and `1_{ξ > 0}` are the indicator functions of the two half-lines, that is, the
tempered distributions of Lebesgue measure restricted to them. Averaging, the principal value has
the Fourier transform `𝓕 PV(1/x) = -πi sign ξ` (`TemperedDistribution.fourier_principalValueInv`).
Dually, the inverse Fourier transforms of these indicator functions are `(2πi)⁻¹ / (x - i0)` and
`-(2πi)⁻¹ / (x + i0)` (`TemperedDistribution.fourierInv_toTemperedDistribution_restrict_Iio` and
`TemperedDistribution.fourierInv_toTemperedDistribution_restrict_Ioi`). These are the
distributions with one-sided spectrum on the line: the positive- and negative-frequency parts of
`δ`, which add up to `δ` by `TemperedDistribution.invAddI0_sub_invSubI0`.

The angular transform `F_p u(p) = ∫ e^{-ipx} u(x) dx` is `𝓕 u(p / 2π)`, and the half-lines are
invariant under this rescaling, so the same formulas hold for `F_p` with `ξ` replaced by `p`.

The proof regularizes. For `ε > 0`,

`1 / (x - iε) = 2πi ∫_{ξ < 0} e^{2π (ε + i x) ξ} dξ`,

so by Fubini and Fourier inversion, `∫ 𝓕 g(x) / (x - iε) dx = 2πi ∫_{ξ < 0} e^{2πεξ} g(ξ) dξ`
for every Schwartz function `g` (`TemperedDistribution.integral_fourier_mul_inv_sub_mul_I`): the
Fourier transform of `1 / (x - iε)` is `2πi e^{2πεξ} 1_{ξ < 0}`. As `ε → 0⁺` the left side tends to
`(1 / (x - i0)) (𝓕 g)` by the Sokhotski–Plemelj formula
(`TemperedDistribution.tendsto_integral_mul_inv_sub_mul_I`) and the right side to
`2πi ∫_{ξ < 0} g(ξ) dξ` by dominated convergence. The transform of `1 / (x + i0)` then follows from
the jump `1 / (x + i0) - 1 / (x - i0) = -2πi δ` and `𝓕 δ = 1`.

## References

* I. M. Gel'fand, G. E. Shilov, *Generalized Functions, Volume 1*, Chapter II, §2.3.
* R. E. Borcherds, A. Barnard, *Lectures on quantum field theory*, §6.
-/

public section

noncomputable section

open Filter MeasureTheory Set Complex Topology
open scoped SchwartzMap Real FourierTransform

namespace TemperedDistribution

/-- `1 / (x - iε) = 2πi ∫_{ξ < 0} e^{2π (ε + i x) ξ} dξ` for `ε > 0`. -/
private theorem inv_ofReal_sub_ofReal_mul_I_eq_integral {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    ((x : ℂ) - ε * I)⁻¹ = 2 * π * I * ∫ ξ in Iio (0 : ℝ), cexp (2 * π * (ε + x * I) * ξ) := by
  have hre : 0 < (2 * π * (ε + x * I) : ℂ).re := by
    simp only [mul_re, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im]
    norm_num
    positivity
  have hne : (x : ℂ) - ε * I ≠ 0 := fun h ↦ by
    have := congrArg im h
    simp at this
    linarith
  rw [← integral_Iic_eq_integral_Iio, integral_exp_mul_complex_Iic hre]
  have hfac : (2 * π * (ε + x * I) : ℂ) = 2 * π * I * ((x : ℂ) - ε * I) := by
    ring_nf
    rw [I_sq]
    ring
  rw [hfac, ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp [hne, Real.pi_ne_zero, I_ne_zero]

/-- The kernel `𝓕 g(x) e^{2π (ε + i x) ξ}` is integrable on `ℝ × (-∞, 0)` for `ε > 0`. -/
private theorem integrable_fourier_mul_cexp (g : 𝓢(ℝ, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    Integrable (Function.uncurry fun (x ξ : ℝ) ↦ 𝓕 g x * cexp (2 * π * (ε + x * I) * ξ))
      (volume.prod (volume.restrict (Iio 0))) := by
  have hexp : IntegrableOn (fun ξ : ℝ ↦ Real.exp (2 * π * ε * ξ)) (Iio 0) :=
    (integrableOn_exp_mul_Iic (by positivity) 0).mono_set Iio_subset_Iic_self
  refine ((𝓕 g).integrable.norm.mul_prod hexp).mono' (by fun_prop) (.of_forall fun p ↦ ?_)
  obtain ⟨x, ξ⟩ := p
  simp [Complex.norm_exp]

/-- **The Fourier transform of `1 / (x - iε)`, pairing form.** For `ε > 0` and a Schwartz
function `g`, `∫ 𝓕 g(x) / (x - iε) dx = 2πi ∫_{ξ < 0} e^{2πεξ} g(ξ) dξ`: the Fourier transform
of `1 / (x - iε)` is `2πi e^{2πεξ} 1_{ξ < 0}`. -/
theorem integral_fourier_mul_inv_sub_mul_I (g : 𝓢(ℝ, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∫ x : ℝ, 𝓕 g x * ((x : ℂ) - ε * I)⁻¹ =
      2 * π * I * ∫ ξ in Iio (0 : ℝ), (Real.exp (2 * π * ε * ξ) : ℂ) * g ξ := by
  -- Write `1 / (x - iε)` as an integral over `ξ < 0` and exchange the integrals.
  calc ∫ x : ℝ, 𝓕 g x * ((x : ℂ) - ε * I)⁻¹
      = 2 * π * I * ∫ x : ℝ, ∫ ξ in Iio (0 : ℝ), 𝓕 g x * cexp (2 * π * (ε + x * I) * ξ) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        simp only [inv_ofReal_sub_ofReal_mul_I_eq_integral hε, integral_const_mul]
        ring
    _ = 2 * π * I * ∫ ξ in Iio (0 : ℝ), ∫ x : ℝ, 𝓕 g x * cexp (2 * π * (ε + x * I) * ξ) := by
        rw [integral_integral_swap (integrable_fourier_mul_cexp g hε)]
    _ = 2 * π * I * ∫ ξ in Iio (0 : ℝ), (Real.exp (2 * π * ε * ξ) : ℂ) * g ξ := by
        congr 1
        refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
        -- The inner integral is the inverse Fourier transform of `𝓕 g`, which is `g`.
        have hinv : 𝓕⁻ (𝓕 (g : ℝ → ℂ)) ξ = g ξ := by
          rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe,
            FourierTransform.fourierInv_fourier_eq]
        beta_reduce
        rw [← hinv, Real.fourierInv_eq', ← SchwartzMap.fourier_coe, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        beta_reduce
        rw [smul_eq_mul, ofReal_exp, ← mul_assoc, mul_comm _ (cexp _), ← Complex.exp_add]
        congr 2
        rw [Real.inner_apply]
        push_cast
        ring

/-- As `ε → 0⁺`, `∫_{ξ < 0} e^{2πεξ} g(ξ) dξ → ∫_{ξ < 0} g(ξ) dξ`, by dominated convergence. -/
private theorem tendsto_setIntegral_Iio_exp_mul (g : 𝓢(ℝ, ℂ)) :
    Tendsto (fun ε : ℝ ↦ ∫ ξ in Iio (0 : ℝ), (Real.exp (2 * π * ε * ξ) : ℂ) * g ξ) (𝓝[>] 0)
      (𝓝 (∫ ξ in Iio (0 : ℝ), g ξ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun ξ ↦ ‖g ξ‖)
    (.of_forall fun ε ↦ by fun_prop) ?_ g.integrable.norm.integrableOn
    (.of_forall fun ξ ↦ ?_)
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine ae_restrict_of_forall_mem measurableSet_Iio fun ξ (hξ : ξ < 0) ↦ ?_
    rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hξ.le
  · have h : Continuous fun ε : ℝ ↦ (Real.exp (2 * π * ε * ξ) : ℂ) * g ξ := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds

/-- **The Fourier transform of `1 / (x - i0)`**: `𝓕 (1 / (x - i0)) = 2πi 1_{ξ < 0}`, where
`1_{ξ < 0}` is the tempered distribution of Lebesgue measure on the negative half-line. -/
theorem fourier_invSubI0 :
    𝓕 invSubI0 = (2 * π * I) • (volume.restrict (Iio (0 : ℝ))).toTemperedDistribution := by
  ext g
  have h : Tendsto (fun ε : ℝ ↦ ∫ x : ℝ, 𝓕 g x * ((x : ℂ) - ε * I)⁻¹) (𝓝[>] 0)
      (𝓝 (2 * π * I * ∫ ξ in Iio (0 : ℝ), g ξ)) := by
    refine ((tendsto_setIntegral_Iio_exp_mul g).const_mul (2 * π * I)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (integral_fourier_mul_inv_sub_mul_I g hε).symm
  have hlim := tendsto_integral_mul_inv_sub_mul_I (𝓕 g)
  rw [← invSubI0_apply] at hlim
  rw [fourier_apply, tendsto_nhds_unique hlim h]
  simp

/-- **The Fourier transform of `1 / (x + i0)`**: `𝓕 (1 / (x + i0)) = -2πi 1_{ξ > 0}`, where
`1_{ξ > 0}` is the tempered distribution of Lebesgue measure on the positive half-line. -/
theorem fourier_invAddI0 :
    𝓕 invAddI0 = (-2 * π * I) • (volume.restrict (Ioi (0 : ℝ))).toTemperedDistribution := by
  have h := congrArg 𝓕 invAddI0_sub_invSubI0
  rw [FourierTransform.fourier_sub, FourierTransform.fourier_smul, fourier_delta_zero,
    fourier_invSubI0, sub_eq_iff_eq_add] at h
  rw [h]
  ext g
  -- Split `∫ g` into the integrals over `ξ < 0` and `ξ ≥ 0`.
  have hsplit :=
    integral_add_compl (measurableSet_Iio (a := (0 : ℝ))) (g.integrable (μ := volume))
  rw [compl_Iio, integral_Ici_eq_integral_Ioi] at hsplit
  simp only [add_apply, smul_apply, smul_eq_mul, Measure.toTemperedDistribution_apply]
  linear_combination (-2 * π * I) * hsplit.symm

/-- **The Fourier transform of `PV(1/x)`**: `𝓕 PV(1/x) = πi (1_{ξ < 0} - 1_{ξ > 0}) = -πi sign ξ`.
-/
theorem fourier_principalValueInv :
    𝓕 principalValueInv = (π * I) • ((volume.restrict (Iio (0 : ℝ))).toTemperedDistribution -
      (volume.restrict (Ioi (0 : ℝ))).toTemperedDistribution) := by
  have h := congrArg 𝓕 invAddI0_add_invSubI0
  rw [FourierTransform.fourier_add, FourierTransform.fourier_smul, fourier_invAddI0,
    fourier_invSubI0] at h
  ext g
  have hg := congrArg (fun u : 𝓢'(ℝ, ℂ) ↦ u g) h
  simp only [add_apply, smul_apply, sub_apply, smul_eq_mul] at hg ⊢
  linear_combination -hg / 2

/-- The inverse Fourier transform of the indicator function `1_{ξ < 0}` of the negative half-line is
`(2πi)⁻¹ / (x - i0)`. -/
theorem fourierInv_toTemperedDistribution_restrict_Iio :
    𝓕⁻ (volume.restrict (Iio (0 : ℝ))).toTemperedDistribution = (2 * π * I)⁻¹ • invSubI0 := by
  have h2πI : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  rw [← FourierTransform.fourierInv_fourier_eq (F := 𝓢'(ℝ, ℂ)) ((2 * π * I)⁻¹ • invSubI0),
    FourierTransform.fourier_smul, fourier_invSubI0, smul_smul, inv_mul_cancel₀ h2πI, one_smul]

/-- The inverse Fourier transform of the indicator function `1_{ξ > 0}` of the positive half-line is
`-(2πi)⁻¹ / (x + i0)`. -/
theorem fourierInv_toTemperedDistribution_restrict_Ioi :
    𝓕⁻ (volume.restrict (Ioi (0 : ℝ))).toTemperedDistribution = -(2 * π * I)⁻¹ • invAddI0 := by
  have h2πI : (-2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  rw [← FourierTransform.fourierInv_fourier_eq (F := 𝓢'(ℝ, ℂ)) (-(2 * π * I)⁻¹ • invAddI0),
    FourierTransform.fourier_smul, fourier_invAddI0, smul_smul,
    show -(2 * π * I)⁻¹ * (-2 * π * I) = 1 by field_simp [h2πI], one_smul]

end TemperedDistribution
