/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.PrincipalValue.Basic
public import TauCeti.MeasureTheory.Measure.TemperateGrowth
public import TauCeti.MeasureTheory.Function.Sign
public import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.PrincipalValue
import TauCeti.Basic.Real.Sign
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Integral.Exp.Complex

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

`1 / (x - iε) = 2πi ∫_{ξ < 0} e^{2π (ε + i x) ξ} dξ`

(`TauCeti.inv_ofReal_sub_ofReal_mul_I_eq_integral`), so by Fubini and Fourier inversion,
`∫ 𝓕 g(x) / (x - iε) dx = 2πi ∫_{ξ < 0} e^{2πεξ} g(ξ) dξ` for every Schwartz function `g`
(`TemperedDistribution.integral_fourier_mul_inv_sub_mul_I`): the Fourier transform of
`1 / (x - iε)` is `2πi e^{2πεξ} 1_{ξ < 0}`. As `ε → 0⁺` the left side tends to
`(1 / (x - i0)) (𝓕 g)` by the Sokhotski–Plemelj formula
(`TemperedDistribution.tendsto_integral_mul_inv_sub_mul_I`) and the right side to
`2πi ∫_{ξ < 0} g(ξ) dξ` by dominated convergence. The transform of `1 / (x + i0)` then follows from
the jump `1 / (x + i0) - 1 / (x - i0) = -2πi δ` and `𝓕 δ = 1`.

We also express the transforms using bounded functions in `L^∞`. The annular principal value
at the origin of the Hilbert transform gives the pairing with the sign function. Fourier
inversion and oddness then give `𝓕 sgn = (πi)⁻¹ PV(1/x)` and the Heaviside transform
`𝓕 1_{[0,∞)} = δ/2 + (2πi)⁻¹ PV(1/x)`.

## References

* I. M. Gel'fand, G. E. Shilov, *Generalized Functions, Volume 1*, Chapter II, §2.3.
* R. E. Borcherds, A. Barnard, *Lectures on quantum field theory*, §6.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer, 2014, Section 5.1.1.
* V. Serov, *Fourier Series, Fourier Transform and Their Applications to Mathematical Physics*,
  Springer, 2017, Chapter 18.
-/

public section

noncomputable section

open Filter MeasureTheory Set Complex Topology
open scoped SchwartzMap Real FourierTransform

namespace TemperedDistribution

/-- The kernel `𝓕 g(x) e^{2π (ε + i x) ξ}` is integrable on `ℝ × (-∞, 0)` for `ε > 0`. -/
private theorem integrable_fourier_mul_cexp (g : 𝓢(ℝ, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    Integrable (Function.uncurry fun (x ξ : ℝ) ↦ 𝓕 g x * cexp (2 * π * (ε + x * I) * ξ))
      (volume.prod (volume.restrict (Iio 0))) := by
  have hexp : IntegrableOn (fun ξ : ℝ ↦ Real.exp (2 * π * ε * ξ)) (Iio 0) :=
    (integrableOn_exp_mul_Iic (by positivity) 0).mono_set Iio_subset_Iic_self
  refine ((𝓕 g).integrable.norm.mul_prod hexp).mono' (by fun_prop) (.of_forall fun p ↦ ?_)
  obtain ⟨x, ξ⟩ := p
  simp [Complex.norm_exp]

/-- Fourier inversion against a damped exponential:
`∫ 𝓕 g(x) e^{2π (ε + i x) ξ} dx = e^{2πεξ} g(ξ)`. -/
private theorem integral_fourier_mul_cexp_eq (g : 𝓢(ℝ, ℂ)) (ε ξ : ℝ) :
    ∫ x : ℝ, 𝓕 g x * cexp (2 * π * (ε + x * I) * ξ) = (Real.exp (2 * π * ε * ξ) : ℂ) * g ξ := by
  have hinv : 𝓕⁻ (𝓕 (g : ℝ → ℂ)) ξ = g ξ := by
    rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe,
      FourierTransform.fourierInv_fourier_eq]
  rw [← hinv, Real.fourierInv_eq', ← SchwartzMap.fourier_coe, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [smul_eq_mul, Real.inner_apply, ofReal_exp]
  rw [← mul_assoc, ← Complex.exp_add, mul_comm]
  congr 2
  push_cast
  ring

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
        simp only [TauCeti.inv_ofReal_sub_ofReal_mul_I_eq_integral hε, integral_const_mul]
        ring
    _ = 2 * π * I * ∫ ξ in Iio (0 : ℝ), ∫ x : ℝ, 𝓕 g x * cexp (2 * π * (ε + x * I) * ξ) := by
        rw [integral_integral_swap (integrable_fourier_mul_cexp g hε)]
    _ = 2 * π * I * ∫ ξ in Iio (0 : ℝ), (Real.exp (2 * π * ε * ξ) : ℂ) * g ξ := by
        congr 1
        exact integral_congr_ae (.of_forall fun ξ ↦ integral_fourier_mul_cexp_eq g ε ξ)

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

open SchwartzMap TauCeti
open scoped ENNReal

/-- **The principal value of a Fourier transform.** For a Schwartz function `φ`,
`PV(1/x) (𝓕 φ) = -iπ ∫ φ(ξ) sgn(ξ) dξ`. -/
theorem principalValueInv_fourier_apply (φ : 𝓢(ℝ, ℂ)) :
    principalValueInv (𝓕 φ) = -(π * I) * ∫ ξ, φ ξ * (Real.sign ξ : ℂ) := by
  -- The principal-value theorem on inverse Fourier transforms, at the origin.
  have h := ((tendstoUniformly_integral_hilbertKernel_fourierInv φ.integrable).tendsto_at
    0).const_mul (π : ℂ)
  refine tendsto_nhds_unique (tendsto_setIntegral_annulus_div_principalValueInv (𝓕 φ))
    (Tendsto.congr (fun q ↦ ?_) (h.trans_eq ?_))
  · rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    simp only [zero_sub, Real.fourierInv_eq_fourier_neg, neg_neg, fourier_coe, real_smul,
      mul_inv, ofReal_mul, ofReal_inv]
    rw [mul_assoc, mul_inv_cancel_left₀ hπ, mul_comm, div_eq_mul_inv]
  · congr 1
    simp only [Real.fourierInv_apply_zero, rieszSymbol_real, one_mul, smul_eq_mul,
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    ring

/-- **The Fourier transform of the principal value**: `𝓕 (PV(1/x)) = -iπ sgn ξ`. -/
theorem fourier_principalValueInv_eq_smul_toLp_sign :
    𝓕 principalValueInv =
      (-(π * I)) • ((memLp_top_ofReal_sign volume).toLp _ : 𝓢'(ℝ, ℂ)) := by
  ext φ
  rw [fourier_apply, principalValueInv_fourier_apply, _root_.smul_apply,
    MemLp.toTemperedDistribution_toLp_apply]
  simp only [smul_eq_mul]

/-! ### The transforms of the sign and of the Heaviside function -/

/-- **The Fourier transform of the sign function**: `𝓕 (sgn x) = (iπ)⁻¹ PV(1/ξ)`. -/
theorem fourier_toLp_sign :
    𝓕 ((memLp_top_ofReal_sign volume).toLp _ : 𝓢'(ℝ, ℂ)) = (π * I)⁻¹ • principalValueInv := by
  have hπ : (π * I : ℂ) ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  ext φ
  -- `𝓕 (𝓕 φ)` is the reflection of `φ`, and `PV(1/x)` is odd.
  have hodd : principalValueInv (𝓕 (𝓕 φ)) = -principalValueInv φ := by
    simp only [principalValueInv_apply, fourier_fourier_apply, neg_neg, ← integral_neg]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    ring
  rw [principalValueInv_fourier_apply, neg_mul, neg_inj] at hodd
  rw [fourier_apply, MemLp.toTemperedDistribution_toLp_apply, _root_.smul_apply, ← hodd,
    smul_eq_mul, inv_mul_cancel_left₀ hπ]
  simp only [smul_eq_mul]

/-- A bounded function equal to `(1 + c sgn x) / 2` almost everywhere defines the tempered
distribution `(1 + c sgn) / 2`. -/
private theorem toLp_eq_smul_add_sign {g : ℝ → ℂ} (hg : MemLp g ∞ volume) (c : ℂ)
    (h : g =ᵐ[volume] fun x ↦ 2⁻¹ * (1 + c * (Real.sign x : ℂ))) :
    (hg.toLp g : 𝓢'(ℝ, ℂ)) = (2⁻¹ : ℂ) •
      (volume.toTemperedDistribution + c • ((memLp_top_ofReal_sign volume).toLp _ : 𝓢'(ℝ, ℂ))) := by
  ext φ
  have hsign : Integrable fun x ↦ φ x * (Real.sign x : ℂ) :=
    φ.integrable.mul_bdd (c := 1) (memLp_top_ofReal_sign volume).aestronglyMeasurable
      (.of_forall fun x ↦ by simpa using Real.abs_sign_le_one x)
  simp only [_root_.smul_apply, _root_.add_apply, MemLp.toTemperedDistribution_toLp_apply,
    Measure.toTemperedDistribution_apply, smul_eq_mul]
  rw [← integral_const_mul c, ← integral_add φ.integrable (hsign.const_mul c),
    ← integral_const_mul]
  refine integral_congr_ae (h.mono fun x hx ↦ ?_)
  simp only [hx]
  ring

/-- Almost everywhere, `1_{[0, ∞)} = (1 + sgn) / 2`. -/
private theorem indicator_Ici_ae_eq :
    (Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℂ)) =ᵐ[volume]
      fun x ↦ 2⁻¹ * (1 + 1 * (Real.sign x : ℂ)) := by
  filter_upwards [volume.ae_ne 0] with x hx
  rcases hx.lt_or_gt with h | h
  · simp [h, Real.sign_of_neg h]
  · simp [h.le, Real.sign_of_pos h, one_add_one_eq_two]

/-- Almost everywhere, `1_{(-∞, 0]} = (1 - sgn) / 2`. -/
private theorem indicator_Iic_ae_eq :
    (Iic (0 : ℝ)).indicator (fun _ ↦ (1 : ℂ)) =ᵐ[volume]
      fun x ↦ 2⁻¹ * (1 + -1 * (Real.sign x : ℂ)) := by
  filter_upwards [volume.ae_ne 0] with x hx
  rcases hx.lt_or_gt with h | h
  · simp [h.le, Real.sign_of_neg h, one_add_one_eq_two]
  · simp [h, Real.sign_of_pos h]

/-- **The Fourier transform of the Heaviside function**:
`𝓕 (1_{[0, ∞)}) = δ / 2 + (2πi)⁻¹ PV(1/ξ)`. -/
theorem fourier_toLp_indicator_Ici :
    𝓕 (((memLp_top_const (μ := volume) (1 : ℂ)).indicator measurableSet_Ici.nullMeasurableSet).toLp
      ((Ici (0 : ℝ)).indicator fun _ ↦ (1 : ℂ)) : 𝓢'(ℝ, ℂ)) =
      (2⁻¹ : ℂ) • delta 0 + (2 * π * I)⁻¹ • principalValueInv := by
  rw [toLp_eq_smul_add_sign _ 1 indicator_Ici_ae_eq, FourierTransform.fourier_smul,
    FourierTransform.fourier_add, one_smul, fourier_toLp_sign, ← fourierInv_delta_zero,
    FourierTransform.fourier_fourierInv_eq, smul_add]
  simp only [smul_smul, mul_inv, mul_assoc]

/-! ### The transforms of the boundary values `1 / (x ± i0)` -/

/-- **The Fourier transform of `1 / (x + i0)`** is `-2πi 1_{[0, ∞)}`. -/
theorem fourier_invAddI0_eq_smul_toLp_indicator_Ici :
    𝓕 invAddI0 = (-(2 * π * I)) •
      (((memLp_top_const (μ := volume) (1 : ℂ)).indicator measurableSet_Ici.nullMeasurableSet).toLp
        ((Ici (0 : ℝ)).indicator fun _ ↦ (1 : ℂ)) : 𝓢'(ℝ, ℂ)) := by
  rw [toLp_eq_smul_add_sign _ 1 indicator_Ici_ae_eq, invAddI0_def, FourierTransform.fourier_sub,
    FourierTransform.fourier_smul, fourier_principalValueInv_eq_smul_toLp_sign,
    fourier_delta_zero]
  module

/-- **The Fourier transform of `1 / (x - i0)`** is `2πi 1_{(-∞, 0]}`. -/
theorem fourier_invSubI0_eq_smul_toLp_indicator_Iic :
    𝓕 invSubI0 = (2 * π * I) •
      (((memLp_top_const (μ := volume) (1 : ℂ)).indicator measurableSet_Iic.nullMeasurableSet).toLp
        ((Iic (0 : ℝ)).indicator fun _ ↦ (1 : ℂ)) : 𝓢'(ℝ, ℂ)) := by
  rw [toLp_eq_smul_add_sign _ (-1) indicator_Iic_ae_eq, invSubI0_def, FourierTransform.fourier_add,
    FourierTransform.fourier_smul, fourier_principalValueInv_eq_smul_toLp_sign,
    fourier_delta_zero]
  module

end TemperedDistribution
