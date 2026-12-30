/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.Distribution.SchwartzSpace.Conjugation
import TauCeti.Analysis.Distribution.SchwartzSpace.Decay
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Exact spectral-flow filter functions

Constructs a purely imaginary, odd, integrable filter `TauCeti.QuantumSpin.SpectralFlow.filter γ`
whose physical-frequency Fourier transform

`physFourier f ω = ∫ t, exp (i ω t) f t`

equals `-1 / ω` whenever `γ ≤ |ω|`, and whose values and tail integrals decay faster than every
negative power of `1 + |t|`. The convention bridge `physFourier_eq_fourierInv` and
`physFourier_eq_fourier` relates `physFourier` explicitly to Mathlib's `-2π` Fourier transforms
`𝓕⁻` and `𝓕`.

Starting from a real, even, smooth, compactly supported cutoff `χ` equal to `1` near `0` and
supported in `(-1/(2π), 1/(2π))`, its inverse Schwartz Fourier transform `unitFilterDensity` is a
real even Schwartz function of integral `1`. Defining the tail function
`unitTail t = ∫ u in Ioi t, unitFilterDensity u`, the unit-scale filter is

`unitFilter t = i * (sign t / 2 - ∫ u in 0..t, unitFilterDensity u)`

(`unitFilter_eq_I_mul_sign_sub_integral`), and the gap-`γ` filter is
`filter γ t = unitFilter (γ * t)`. Integration by parts on `(0, ∞)` and oddness on `(-∞, 0)`
produce the jump at `t = 0` that yields `physFourier (filter γ) ω = -ω⁻¹` for `γ ≤ |ω|`.

## Main definitions

* `TauCeti.QuantumSpin.SpectralFlow.physFourier`: the physical-frequency Fourier transform
  `ω ↦ ∫ t, exp (i ω t) f t`.
* `TauCeti.QuantumSpin.SpectralFlow.unitFilterDensity`: the real even Schwartz function `φ` of
  integral `1` whose physical-frequency transform is a smooth even cutoff supported in `(-1, 1)`.
* `TauCeti.QuantumSpin.SpectralFlow.unitFilter`: the unit-scale exact spectral-flow filter.
* `TauCeti.QuantumSpin.SpectralFlow.filter`: the gap-`γ` rescaled filter `t ↦ unitFilter (γ * t)`.

## Main results

* `TauCeti.QuantumSpin.SpectralFlow.physFourier_eq_fourierInv` and
  `TauCeti.QuantumSpin.SpectralFlow.physFourier_eq_fourier`: explicit conversion to Mathlib's
  `-2π` Fourier convention.
* `TauCeti.QuantumSpin.SpectralFlow.filter_neg`, `TauCeti.QuantumSpin.SpectralFlow.re_filter`,
  `TauCeti.QuantumSpin.SpectralFlow.star_filter`: oddness and pure imaginariness of `filter γ`.
* `TauCeti.QuantumSpin.SpectralFlow.exists_pow_mul_norm_filter_le` and
  `TauCeti.QuantumSpin.SpectralFlow.exists_integral_tail_norm_filter_le`: faster-than-every-power
  pointwise and tail-integral decay for `0 < γ`.
* `TauCeti.QuantumSpin.SpectralFlow.tsupport_physFourier_unitFilterDensity_subset` and
  `TauCeti.QuantumSpin.SpectralFlow.tsupport_physFourier_unitFilterDensity_div_subset`: strict
  topological-support inclusion of the unit and gap-`γ` physical-frequency cutoffs in `(-1, 1)` and
  `(-γ, γ)`.
* `TauCeti.QuantumSpin.SpectralFlow.physFourier_filter`: `physFourier (filter γ) ω = -ω⁻¹` for
  `0 < γ` and `γ ≤ |ω|`.

## References

* S. Bravyi, M. B. Hastings, and S. Michalakis, *Topological quantum order: stability under local
  perturbations*, arXiv:1001.0344v1, Lemma 7.1, (7.2)–(7.8), pp. 34–35, and (7.16), p. 37.
-/

public section

noncomputable section

open Complex MeasureTheory Set Filter
open scoped FourierTransform SchwartzMap Topology

namespace TauCeti.QuantumSpin.SpectralFlow

/-! ### Physical-frequency Fourier transform -/

/-- The physical-frequency Fourier transform `ω ↦ ∫ t, exp (i ω t) f t`. -/
def physFourier (f : ℝ → ℂ) (ω : ℝ) : ℂ :=
  ∫ t : ℝ, Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) * f t

theorem physFourier_def (f : ℝ → ℂ) (ω : ℝ) :
    physFourier f ω = ∫ t : ℝ, Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) * f t :=
  (rfl)

/-- Bridge between the physical-frequency Fourier transform and Mathlib's inverse Fourier
transform `𝓕⁻` (which uses the `+2π` exponent). -/
theorem physFourier_eq_fourierInv (f : ℝ → ℂ) (ω : ℝ) :
    physFourier f ω = 𝓕⁻ f (ω / (2 * Real.pi)) := by
  rw [physFourier_def, Real.fourierInv_eq]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  have h := TauCeti.exp_inner_mul_I_eq_fourierChar t ω
  dsimp only
  rw [Circle.smul_def, smul_eq_mul,
    show Complex.I * ((ω * t : ℝ) : ℂ) = ((inner ℝ t ω : ℝ) : ℂ) * Complex.I by
      rw [RCLike.inner_apply, conj_trivial]; push_cast; ring, h]
  refine congrArg (· * f t) (congrArg (fun x : ℝ ↦ (𝐞 x : ℂ)) ?_)
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
  ring

/-- Bridge between the physical-frequency Fourier transform and Mathlib's forward Fourier
transform `𝓕` (which uses the `-2π` exponent). -/
theorem physFourier_eq_fourier (f : ℝ → ℂ) (ω : ℝ) :
    physFourier f ω = 𝓕 f (-(ω / (2 * Real.pi))) := by
  rw [physFourier_eq_fourierInv, Real.fourierInv_eq_fourier_neg]

/-- Scaling rule for the physical-frequency Fourier transform under positive time dilation. -/
theorem physFourier_comp_mul (f : ℝ → ℂ) {c : ℝ} (hc : 0 < c) (ω : ℝ) :
    physFourier (fun t ↦ f (c * t)) ω = (c : ℂ)⁻¹ * physFourier f (ω / c) := by
  rw [physFourier_eq_fourierInv, physFourier_eq_fourierInv,
    show (fun t : ℝ ↦ f (c * t)) = fun t ↦ f (c • t) from rfl,
    TauCeti.fourierInv_comp_smul]
  simp only [Module.finrank_self, pow_one, abs_of_pos hc, Complex.real_smul,
    Complex.ofReal_inv, smul_eq_mul]
  refine congrArg ((c : ℂ)⁻¹ * ·) (congrArg (𝓕⁻ f) ?_)
  ring

/-! ### Unit-scale cutoff and Schwartz filter density -/

/-- A fixed smooth even bump function equal to `1` on `[-1/2, 1/2]` with topological support
`[-3/4, 3/4] ⊆ (-1, 1)`. -/
private def unitBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩

/-- The complex Schwartz cutoff `ξ ↦ unitBump (2π ξ)`, whose topological support is contained in
`(-1/(2π), 1/(2π))`. -/
private def unitCutoff : 𝓢(ℝ, ℂ) :=
  unitBump.lowPassSchwartz (R := (2 * Real.pi)⁻¹) (inv_ne_zero (by positivity))

private theorem unitCutoff_apply (ξ : ℝ) :
    unitCutoff ξ = (unitBump (2 * Real.pi * ξ) : ℂ) := by
  simp [unitCutoff, ContDiffBump.lowPassSchwartz_apply, smul_eq_mul]

private theorem unitCutoff_neg (ξ : ℝ) : unitCutoff (-ξ) = unitCutoff ξ := by
  simp [unitCutoff_apply, mul_neg, unitBump.neg]

private theorem unitCutoff_zero : unitCutoff 0 = 1 := by
  rw [unitCutoff_apply, mul_zero,
    unitBump.one_of_mem_closedBall (Metric.mem_closedBall_self unitBump.rIn_pos.le),
    Complex.ofReal_one]

/-- The inverse Fourier transform of `unitCutoff`, as a complex Schwartz function. -/
private def unitDensityC : 𝓢(ℝ, ℂ) := 𝓕⁻ unitCutoff

private theorem unitDensityC_neg (t : ℝ) : unitDensityC (-t) = unitDensityC t := by
  have h : 𝓕⁻ (unitCutoff : ℝ → ℂ) (-t) = 𝓕⁻ (unitCutoff : ℝ → ℂ) t := by
    rw [Real.fourierInv_eq, Real.fourierInv_eq, ← MeasureTheory.integral_neg_eq_self]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [unitCutoff_neg]
    congr 2
    simp [RCLike.inner_apply]
  simpa [unitDensityC, SchwartzMap.fourierInv_coe] using h

private theorem unitDensityC_im (t : ℝ) : (unitDensityC t).im = 0 := by
  have hconj : star (unitDensityC t) = unitDensityC t := by
    have hfix :
        SchwartzMap.conjPostcompCLM (starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap unitCutoff =
          unitCutoff := by
      ext ξ
      simp [unitCutoff_apply]
    have h1 := SchwartzMap.fourier_conjPostcompCLM_apply
      (starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap unitCutoff (-t)
    rw [hfix, ← SchwartzMap.fourierInv_apply_eq_fourier_neg] at h1
    have h2 : unitDensityC t = star (unitDensityC (-t)) := by
      simpa [unitDensityC, SchwartzMap.conjPostcompCLM_apply] using h1
    rw [unitDensityC_neg] at h2
    exact h2.symm
  have := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at this
  linarith

/-- The real even Schwartz density `φ` of integral `1` whose physical-frequency transform is a
smooth even cutoff supported in `(-1, 1)`. -/
def unitFilterDensity : 𝓢(ℝ, ℝ) :=
  SchwartzMap.postcompCLM Complex.reCLM unitDensityC

private theorem ofReal_unitFilterDensity (t : ℝ) : (unitFilterDensity t : ℂ) = unitDensityC t := by
  apply Complex.ext
  · simp [unitFilterDensity, SchwartzMap.postcompCLM_apply]
  · simp [unitDensityC_im]

/-- The filter density `unitFilterDensity` is even. -/
theorem unitFilterDensity_neg (t : ℝ) : unitFilterDensity (-t) = unitFilterDensity t := by
  have h := congrArg Complex.re (unitDensityC_neg t)
  simpa [unitFilterDensity, SchwartzMap.postcompCLM_apply] using h

/-- The filter density `unitFilterDensity` has total integral `1`. -/
theorem integral_unitFilterDensity : ∫ t : ℝ, unitFilterDensity t = 1 := by
  have hC : ∫ t : ℝ, unitDensityC t = 1 := by
    rw [unitDensityC, SchwartzMap.integral_fourierInv_eq_apply_zero, unitCutoff_zero]
  have h := congrArg Complex.re hC
  rw [← RCLike.re_eq_complex_re, ← RCLike.reCLM_apply (K := ℂ),
    ← ContinuousLinearMap.integral_comp_comm _ unitDensityC.integrable] at h
  simpa [unitFilterDensity, SchwartzMap.postcompCLM_apply] using h

/-- By evenness and total integral `1`, the filter density integrates to `1 / 2` on `(0, ∞)`. -/
theorem integral_Ioi_unitFilterDensity :
    ∫ t in Set.Ioi (0 : ℝ), unitFilterDensity t = 1 / 2 := by
  have h := integral_comp_abs (f := (unitFilterDensity : ℝ → ℝ))
  have habs : (fun x : ℝ ↦ unitFilterDensity |x|) = unitFilterDensity := funext fun x ↦ by
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_neg hx, unitFilterDensity_neg]
  rw [habs, integral_unitFilterDensity] at h
  linarith

private theorem physFourier_unitFilterDensity_eq (ω : ℝ) :
    physFourier (fun t ↦ (unitFilterDensity t : ℂ)) ω = (unitBump ω : ℂ) := by
  have heq : (fun t ↦ (unitFilterDensity t : ℂ)) = (unitDensityC : ℝ → ℂ) :=
    funext ofReal_unitFilterDensity
  rw [heq, physFourier_eq_fourier, ← SchwartzMap.fourier_coe]
  change (𝓕 (𝓕⁻ unitCutoff) : 𝓢(ℝ, ℂ)) (-(ω / (2 * Real.pi))) = (unitBump ω : ℂ)
  rw [FourierTransform.fourier_fourierInv_eq, unitCutoff_neg, unitCutoff_apply,
    mul_div_cancel₀ _ (by positivity)]

/-- The physical-frequency transform of `unitFilterDensity` has topological support contained in
the open interval `(-1, 1)`. -/
theorem tsupport_physFourier_unitFilterDensity_subset :
    tsupport (physFourier (fun t ↦ (unitFilterDensity t : ℂ))) ⊆ Set.Ioo (-1 : ℝ) 1 := by
  have hfun : physFourier (fun t ↦ (unitFilterDensity t : ℂ)) =
      fun ω ↦ (unitBump ω : ℂ) := funext physFourier_unitFilterDensity_eq
  rw [hfun]
  refine (tsupport_comp_subset Complex.ofReal_zero unitBump).trans ?_
  rw [unitBump.tsupport_eq]
  intro ω hω
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hω
  change |ω| ≤ (3 / 4 : ℝ) at hω
  rw [Set.mem_Ioo]
  exact abs_lt.1 (lt_of_le_of_lt hω (by norm_num))

/-- For `0 < γ`, the `γ`-rescaled physical-frequency cutoff
`ω ↦ physFourier (fun t ↦ (unitFilterDensity t : ℂ)) (ω / γ)` has topological support contained
in the open interval `(-γ, γ)`. -/
theorem tsupport_physFourier_unitFilterDensity_div_subset {γ : ℝ} (hγ : 0 < γ) :
    tsupport (fun ω : ℝ ↦ physFourier (fun t ↦ (unitFilterDensity t : ℂ)) (ω / γ)) ⊆
      Set.Ioo (-γ) γ := by
  refine (tsupport_comp_subset_preimage
    (physFourier (fun t ↦ (unitFilterDensity t : ℂ))) (continuous_id.div_const γ)).trans ?_
  intro ω hω
  have h := tsupport_physFourier_unitFilterDensity_subset hω
  rw [Set.mem_Ioo, div_lt_iff₀ hγ, lt_div_iff₀ hγ] at h
  simpa [Set.mem_Ioo] using h

/-- The physical-frequency transform of `unitFilterDensity` vanishes for `1 ≤ |ω|`. -/
theorem physFourier_unitFilterDensity_eq_zero {ω : ℝ} (hω : 1 ≤ |ω|) :
    physFourier (fun t ↦ (unitFilterDensity t : ℂ)) ω = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦
    not_lt.2 hω (abs_lt.2 (tsupport_physFourier_unitFilterDensity_subset h))

/-! ### Elementary inverse-power tail integral -/

private theorem hasDerivAt_neg_inv_one_add_pow (k : ℕ) {u : ℝ} (hu : 0 < 1 + u) :
    HasDerivAt (fun x : ℝ ↦ -(((k + 1 : ℕ) : ℝ) * (1 + x) ^ (k + 1))⁻¹)
      (((1 + u) ^ (k + 2))⁻¹) u := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 u := (hasDerivAt_id u).const_add 1
  have h2 : HasDerivAt (fun x : ℝ ↦ ((k + 1 : ℕ) : ℝ) * (1 + x) ^ (k + 1))
      (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * (1 + u) ^ k)) u :=
    ((h1.pow (k + 1)).congr_deriv (by simp only [Nat.add_sub_cancel, mul_one])).const_mul _
  have hne : ((k + 1 : ℕ) : ℝ) * (1 + u) ^ (k + 1) ≠ 0 :=
    mul_ne_zero (by positivity) (pow_ne_zero _ hu.ne')
  refine (h2.inv hne).neg.congr_deriv ?_
  have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hu' : 1 + u ≠ 0 := hu.ne'
  field_simp [hk, hu']
  ring

private theorem tendsto_neg_inv_one_add_pow (k : ℕ) :
    Tendsto (fun x : ℝ ↦ -(((k + 1 : ℕ) : ℝ) * (1 + x) ^ (k + 1))⁻¹) atTop (𝓝 0) := by
  have hgrow : Tendsto (fun x : ℝ ↦ ((k + 1 : ℕ) : ℝ) * (1 + x) ^ (k + 1)) atTop atTop :=
    ((tendsto_pow_atTop (Nat.succ_ne_zero k)).comp
      (tendsto_atTop_add_const_left atTop 1 tendsto_id)).const_mul_atTop (by positivity)
  simpa using (tendsto_inv_atTop_zero.comp hgrow).neg

private theorem integrableOn_Ioi_inv_one_add_pow (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun u : ℝ ↦ ((1 + u) ^ (k + 2))⁻¹) (Set.Ioi t) :=
  integrableOn_Ioi_deriv_of_nonneg
    (hasDerivAt_neg_inv_one_add_pow k (by linarith)).continuousAt.continuousWithinAt
    (fun u hu ↦ hasDerivAt_neg_inv_one_add_pow k (by linarith [mem_Ioi.1 hu]))
    (fun u hu ↦ inv_nonneg.2 (pow_nonneg (by linarith [mem_Ioi.1 hu]) _))
    (tendsto_neg_inv_one_add_pow k)

/-- Exact value of the improper integral `∫ u in Ioi t, ((1 + u) ^ (k + 2))⁻¹` for `0 ≤ t`. -/
private theorem integral_Ioi_inv_one_add_pow (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ u in Set.Ioi t, ((1 + u) ^ (k + 2))⁻¹ = (((k + 1 : ℕ) : ℝ) * (1 + t) ^ (k + 1))⁻¹ := by
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto
    (hasDerivAt_neg_inv_one_add_pow k (by linarith)).continuousAt.continuousWithinAt
    (fun u hu ↦ hasDerivAt_neg_inv_one_add_pow k (by linarith [mem_Ioi.1 hu]))
    (integrableOn_Ioi_inv_one_add_pow k ht)
    (tendsto_neg_inv_one_add_pow k)
  simpa using h

/-! ### The tail function and exact spectral-flow filter -/

/-- The upper tail `t ↦ ∫ u in Ioi t, unitFilterDensity u`. -/
private def unitTail (t : ℝ) : ℝ :=
  ∫ u in Set.Ioi t, unitFilterDensity u

private theorem unitTail_zero : unitTail 0 = 1 / 2 :=
  integral_Ioi_unitFilterDensity

private theorem unitTail_eq_half_sub_intervalIntegral (t : ℝ) :
    unitTail t = 1 / 2 - ∫ u in (0 : ℝ)..t, unitFilterDensity u := by
  have hI : Integrable (unitFilterDensity : ℝ → ℝ) := unitFilterDensity.integrable
  have hadd := intervalIntegral.integral_interval_add_Ioi
    (f := (unitFilterDensity : ℝ → ℝ)) (a := (0 : ℝ)) (b := t) hI.integrableOn hI.integrableOn
  change (∫ u in (0 : ℝ)..t, unitFilterDensity u) + unitTail t = unitTail 0 at hadd
  rw [unitTail_zero] at hadd
  linarith

private theorem hasDerivAt_unitTail (t : ℝ) :
    HasDerivAt unitTail (-unitFilterDensity t) t := by
  have heq : unitTail = fun x ↦ 1 / 2 - ∫ u in (0 : ℝ)..x, unitFilterDensity u :=
    funext unitTail_eq_half_sub_intervalIntegral
  rw [heq]
  exact ((unitFilterDensity.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt.const_sub
    (1 / 2)).congr_deriv (by ring)

private theorem continuous_unitTail : Continuous unitTail :=
  continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_unitTail t).continuousAt

/-- Superpolynomial decay of `unitTail` on `[0, ∞)`. -/
private theorem exists_pow_mul_abs_unitTail_le (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → (1 + t) ^ k * |unitTail t| ≤ C := by
  obtain ⟨D, hD0, hD⟩ :=
    unitFilterDensity.exists_norm_le_mul_one_add_norm_pow_inv (E' := ℝ) (k + 2)
  refine ⟨D / ((k + 1 : ℕ) : ℝ), div_nonneg hD0 (by positivity), fun t ht ↦ ?_⟩
  have hbound : ∀ u ∈ Set.Ioi t, ‖unitFilterDensity u‖ ≤ D * ((1 + u) ^ (k + 2))⁻¹ := by
    intro u hu
    have hu0 : 0 ≤ u := le_trans ht (le_of_lt hu)
    simpa [Real.norm_of_nonneg hu0] using hD 1 u u (by simp)
  have hint := (integrableOn_Ioi_inv_one_add_pow k ht).const_mul D
  have htail : |unitTail t| ≤ D * (((k + 1 : ℕ) : ℝ) * (1 + t) ^ (k + 1))⁻¹ := by
    rw [unitTail, ← Real.norm_eq_abs]
    calc ‖∫ u in Set.Ioi t, unitFilterDensity u‖
        ≤ ∫ u in Set.Ioi t, ‖unitFilterDensity u‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u in Set.Ioi t, D * ((1 + u) ^ (k + 2))⁻¹ :=
          setIntegral_mono_on unitFilterDensity.integrable.integrableOn.norm hint
            measurableSet_Ioi hbound
      _ = D * (((k + 1 : ℕ) : ℝ) * (1 + t) ^ (k + 1))⁻¹ := by
          rw [integral_const_mul, integral_Ioi_inv_one_add_pow k ht]
  calc (1 + t) ^ k * |unitTail t|
      ≤ (1 + t) ^ k * (D * (((k + 1 : ℕ) : ℝ) * (1 + t) ^ (k + 1))⁻¹) :=
        mul_le_mul_of_nonneg_left htail (by positivity)
    _ = (D / ((k + 1 : ℕ) : ℝ)) * (1 + t)⁻¹ := by
        have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have ht' : 1 + t ≠ 0 := by linarith
        rw [pow_succ]; field_simp [hk, ht']
    _ ≤ D / ((k + 1 : ℕ) : ℝ) :=
        mul_le_of_le_one_right (div_nonneg hD0 (by positivity))
          (inv_le_one_of_one_le₀ (by linarith))

/-- The unit-scale exact spectral-flow filter `F₁`: purely imaginary, odd, integrable, with
superpolynomial decay and `physFourier unitFilter ω = -ω⁻¹` for `1 ≤ |ω|`. -/
def unitFilter (t : ℝ) : ℂ :=
  if 0 < t then Complex.I * (unitTail t : ℂ)
  else if t < 0 then -Complex.I * (unitTail (-t) : ℂ)
  else 0

/-- The gap-`γ` rescaled exact spectral-flow filter `t ↦ unitFilter (γ * t)`. -/
def filter (γ t : ℝ) : ℂ :=
  unitFilter (γ * t)

theorem filter_def (γ t : ℝ) : filter γ t = unitFilter (γ * t) := (rfl)

@[simp]
theorem filter_one (t : ℝ) : filter 1 t = unitFilter t := by
  simp [filter_def]

/-- Expression of `unitFilter` in terms of `Real.sign` and the primitive of `unitFilterDensity`. -/
theorem unitFilter_eq_I_mul_sign_sub_integral (t : ℝ) :
    unitFilter t =
      Complex.I * (((Real.sign t / 2 - ∫ u in (0 : ℝ)..t, unitFilterDensity u : ℝ) : ℂ)) := by
  unfold unitFilter
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [ite_eq_right (not_lt_of_gt ht), ite_eq_left ht, Real.sign_of_neg ht,
      unitTail_eq_half_sub_intervalIntegral (-t)]
    have heven : ∫ u in (0 : ℝ)..(-t), unitFilterDensity u =
        -(∫ u in (0 : ℝ)..t, unitFilterDensity u) := by
      have h := intervalIntegral.integral_comp_neg (f := (unitFilterDensity : ℝ → ℝ))
        (a := t) (b := 0)
      simp only [neg_zero, unitFilterDensity_neg] at h
      rw [← h, intervalIntegral.integral_symm]
    rw [heven]
    push_cast
    ring
  · simp [Real.sign_zero]
  · rw [ite_eq_left ht, Real.sign_of_pos ht, unitTail_eq_half_sub_intervalIntegral t]

/-- `unitFilter` is odd. -/
@[simp]
theorem unitFilter_neg (t : ℝ) : unitFilter (-t) = -unitFilter t := by
  unfold unitFilter
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [ite_eq_left (neg_pos.2 ht), ite_eq_right (not_lt_of_gt ht), ite_eq_left ht]
    ring
  · simp
  · rw [ite_eq_right (not_lt_of_gt (neg_neg_of_pos ht)), ite_eq_left (neg_neg_of_pos ht),
      ite_eq_left ht]
    simp

/-- `filter γ` is odd. -/
@[simp]
theorem filter_neg (γ t : ℝ) : filter γ (-t) = -filter γ t := by
  rw [filter_def, filter_def, mul_neg, unitFilter_neg]

@[simp]
theorem unitFilter_zero : unitFilter 0 = 0 := by
  simp [unitFilter]

@[simp]
theorem filter_zero (γ : ℝ) : filter γ 0 = 0 := by
  simp [filter_def]

/-- `unitFilter` is purely imaginary. -/
@[simp]
theorem re_unitFilter (t : ℝ) : (unitFilter t).re = 0 := by
  unfold unitFilter
  split_ifs <;> simp

/-- `filter γ` is purely imaginary. -/
@[simp]
theorem re_filter (γ t : ℝ) : (filter γ t).re = 0 :=
  re_unitFilter (γ * t)

/-- `filter γ` takes skew-adjoint scalar values (`star (filter γ t) = -filter γ t`). -/
@[simp]
theorem star_filter (γ t : ℝ) : star (filter γ t) = -filter γ t := by
  apply Complex.ext <;> simp [re_filter]

/-- `unitFilter` is Borel measurable. -/
theorem measurable_unitFilter : Measurable unitFilter := by
  refine Measurable.ite measurableSet_Ioi (measurable_const.mul
    (Complex.continuous_ofReal.measurable.comp continuous_unitTail.measurable)) ?_
  exact Measurable.ite measurableSet_Iio (measurable_const.mul
    (Complex.continuous_ofReal.measurable.comp
      (continuous_unitTail.comp continuous_neg).measurable)) measurable_const

/-- `filter γ` is Borel measurable. -/
theorem measurable_filter (γ : ℝ) : Measurable (filter γ) :=
  measurable_unitFilter.comp (measurable_const.mul measurable_id)

theorem aestronglyMeasurable_filter (γ : ℝ) : AEStronglyMeasurable (filter γ) volume :=
  (measurable_filter γ).aestronglyMeasurable

private theorem norm_unitFilter (t : ℝ) :
    ‖unitFilter t‖ = if t = 0 then 0 else |unitTail (|t|)| := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [ite_eq_right ht.ne, unitFilter, ite_eq_right (not_lt_of_gt ht), ite_eq_left ht,
      abs_of_neg ht]
    simp
  · simp [unitFilter]
  · rw [ite_eq_right ht.ne', unitFilter, ite_eq_left ht, abs_of_pos ht]
    simp

/-- Superpolynomial pointwise decay of `unitFilter`. -/
theorem exists_pow_mul_norm_unitFilter_le (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, (1 + |t|) ^ k * ‖unitFilter t‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_pow_mul_abs_unitTail_le k
  refine ⟨C, hC0, fun t ↦ ?_⟩
  rw [norm_unitFilter]
  split_ifs
  · simpa using hC0
  · exact hC |t| (abs_nonneg t)

/-- Superpolynomial pointwise decay of `filter γ` for `0 < γ`. -/
theorem exists_pow_mul_norm_filter_le {γ : ℝ} (hγ : 0 < γ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, (1 + |t|) ^ k * ‖filter γ t‖ ≤ C := by
  obtain ⟨C₀, hC₀, hbound⟩ := exists_pow_mul_norm_unitFilter_le k
  set m : ℝ := min 1 γ
  refine ⟨C₀ / m ^ k, div_nonneg hC₀ (by positivity), fun t ↦ ?_⟩
  have hscale : m * (1 + |t|) ≤ 1 + |γ * t| := by
    rw [abs_mul, abs_of_pos hγ]
    nlinarith [min_le_left (1 : ℝ) γ, min_le_right (1 : ℝ) γ, abs_nonneg t]
  have hpow : m ^ k * (1 + |t|) ^ k ≤ (1 + |γ * t|) ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hscale k
  rw [filter_def, le_div_iff₀ (by positivity)]
  calc (1 + |t|) ^ k * ‖unitFilter (γ * t)‖ * m ^ k
      = (m ^ k * (1 + |t|) ^ k) * ‖unitFilter (γ * t)‖ := by ring
    _ ≤ (1 + |γ * t|) ^ k * ‖unitFilter (γ * t)‖ :=
        mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ ≤ C₀ := hbound (γ * t)

/-- `filter γ` is integrable for every `0 < γ`. -/
theorem integrable_filter {γ : ℝ} (hγ : 0 < γ) : Integrable (filter γ) := by
  obtain ⟨C, _, hC⟩ := exists_pow_mul_norm_filter_le hγ 2
  have hIoi : IntegrableOn (fun t : ℝ ↦ ((1 + |t|) ^ 2)⁻¹) (Set.Ioi 0) :=
    (integrableOn_Ioi_inv_one_add_pow 0 le_rfl).congr_fun
      (fun t ht ↦ by rw [abs_of_pos ht]) measurableSet_Ioi
  have hIic : IntegrableOn (fun t : ℝ ↦ ((1 + |t|) ^ 2)⁻¹) (Set.Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    have hemb : MeasurableEmbedding (fun x : ℝ ↦ -x) := (Homeomorph.neg ℝ).measurableEmbedding
    rw [hemb.integrableOn_map_iff]
    simpa [Function.comp_def, abs_neg] using (integrableOn_Ici_iff_integrableOn_Ioi).2 hIoi
  have huniv : Integrable (fun t : ℝ ↦ ((1 + |t|) ^ 2)⁻¹) := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact hIic.union hIoi
  refine (huniv.const_mul C).mono' (aestronglyMeasurable_filter γ) (.of_forall fun t ↦ ?_)
  have hpos : 0 < (1 + |t|) ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
  exact hC t

/-- Superpolynomial decay of the tail integral `∫_{|t| > R} ‖filter γ t‖ dt` for `0 < γ`. -/
theorem exists_integral_tail_norm_filter_le {γ : ℝ} (hγ : 0 < γ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 ≤ R →
      ∫ t in {t : ℝ | R < |t|}, ‖filter γ t‖ ≤ C / (1 + R) ^ k := by
  obtain ⟨D, hD0, hD⟩ := exists_pow_mul_norm_filter_le hγ (k + 2)
  refine ⟨2 * D / ((k + 1 : ℕ) : ℝ), div_nonneg (by positivity) (by positivity), fun R hR ↦ ?_⟩
  have hset : {t : ℝ | R < |t|} = Set.Iio (-R) ∪ Set.Ioi R := by
    ext t
    simp only [mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi, lt_abs]
    exact ⟨fun h ↦ h.elim Or.inr fun h' ↦ Or.inl (by linarith),
      fun h ↦ h.elim (fun h' ↦ Or.inr (by linarith)) Or.inl⟩
  have hdisj : Disjoint (Set.Iio (-R)) (Set.Ioi R) :=
    disjoint_left.2 fun _ h1 h2 ↦ by linarith [mem_Iio.1 h1, mem_Ioi.1 h2]
  have hneg : ∫ t in Set.Iio (-R), ‖filter γ t‖ = ∫ t in Set.Ioi R, ‖filter γ t‖ := by
    rw [← integral_Iic_eq_integral_Iio, ← integral_comp_neg_Ioi R]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp [filter_neg]
  rw [hset, setIntegral_union hdisj measurableSet_Ioi
      (integrable_filter hγ).norm.integrableOn (integrable_filter hγ).norm.integrableOn, hneg]
  have hbound : ∀ t ∈ Set.Ioi R, ‖filter γ t‖ ≤ D * ((1 + t) ^ (k + 2))⁻¹ := by
    intro t ht
    have ht0 : 0 ≤ t := le_trans hR (le_of_lt ht)
    have hpos : 0 < (1 + t) ^ (k + 2) := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
    simpa [abs_of_nonneg ht0] using hD t
  have hIoi_le : ∫ t in Set.Ioi R, ‖filter γ t‖ ≤
      D * (((k + 1 : ℕ) : ℝ) * (1 + R) ^ (k + 1))⁻¹ := by
    calc ∫ t in Set.Ioi R, ‖filter γ t‖
        ≤ ∫ t in Set.Ioi R, D * ((1 + t) ^ (k + 2))⁻¹ :=
          setIntegral_mono_on (integrable_filter hγ).norm.integrableOn
            ((integrableOn_Ioi_inv_one_add_pow k hR).const_mul D) measurableSet_Ioi hbound
      _ = D * (((k + 1 : ℕ) : ℝ) * (1 + R) ^ (k + 1))⁻¹ := by
          rw [integral_const_mul, integral_Ioi_inv_one_add_pow k hR]
  calc (∫ t in Set.Ioi R, ‖filter γ t‖) + ∫ t in Set.Ioi R, ‖filter γ t‖
      ≤ 2 * (D * (((k + 1 : ℕ) : ℝ) * (1 + R) ^ (k + 1))⁻¹) := by linarith
    _ = (2 * D / ((k + 1 : ℕ) : ℝ) / (1 + R) ^ k) * (1 + R)⁻¹ := by
        have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hR' : 1 + R ≠ 0 := by linarith
        rw [pow_succ]; field_simp [hk, hR']
    _ ≤ 2 * D / ((k + 1 : ℕ) : ℝ) / (1 + R) ^ k :=
        mul_le_of_le_one_right (div_nonneg (div_nonneg (by positivity) (by positivity))
          (by positivity)) (inv_le_one_of_one_le₀ (by linarith))

/-! ### Physical-frequency Fourier transform of the filter -/

private theorem integrable_cexp_mul_of_integrable (ω : ℝ) {f : ℝ → ℂ} (hf : Integrable f) :
    Integrable (fun t : ℝ ↦ Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) * f t) := by
  refine hf.norm.mono' ?_ (.of_forall fun t ↦ ?_)
  · exact ((Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id)))).aestronglyMeasurable).mul
      hf.aestronglyMeasurable
  · rw [norm_mul, show Complex.I * ((ω * t : ℝ) : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Integration by parts for `unitTail` on `[0, R]` against `exp (i ω t)`. -/
private theorem intervalIntegral_cexp_mul_unitTail {ω : ℝ} (hω : ω ≠ 0) (R : ℝ) :
    ∫ t in (0 : ℝ)..R, Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) * (unitTail t : ℂ) =
      (Complex.exp (Complex.I * ((ω * R : ℝ) : ℂ)) / (Complex.I * (ω : ℂ))) * (unitTail R : ℂ) -
        (1 / (Complex.I * (ω : ℂ))) * (unitTail 0 : ℂ) +
        (1 / (Complex.I * (ω : ℂ))) *
          ∫ t in (0 : ℝ)..R, Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) *
            (unitFilterDensity t : ℂ) := by
  have hIω : Complex.I * (ω : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hω)
  let u : ℝ → ℂ := fun t ↦ (unitTail t : ℂ)
  let u' : ℝ → ℂ := fun t ↦ -(unitFilterDensity t : ℂ)
  let v : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) / (Complex.I * (ω : ℂ))
  let v' : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ))
  have hu : ∀ t ∈ Set.uIcc (0 : ℝ) R, HasDerivAt u (u' t) t := fun t _ ↦ by
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_unitTail t)
    simpa [u, u', Function.comp_def] using h
  have hv : ∀ t ∈ Set.uIcc (0 : ℝ) R, HasDerivAt v (v' t) t := fun t _ ↦ by
    have hl : HasDerivAt (fun x : ℝ ↦ Complex.I * ((ω * x : ℝ) : ℂ)) (Complex.I * (ω : ℂ)) t :=
      by simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_id t).const_mul ω)).const_mul Complex.I
    exact (hl.cexp.div_const (Complex.I * (ω : ℂ))).congr_deriv (by
      simp [v', mul_div_cancel_right₀ _ hIω])
  have hcu : Continuous u' := (Complex.continuous_ofReal.comp unitFilterDensity.continuous).neg
  have hcv : Continuous v' := Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (hcu.intervalIntegrable 0 R) (hcv.intervalIntegrable 0 R)
  have hswap : ∫ t in (0 : ℝ)..R, Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) * (unitTail t : ℂ) =
      ∫ t in (0 : ℝ)..R, u t * v' t :=
    intervalIntegral.integral_congr fun t _ ↦ by simp [u, v', mul_comm]
  have htail_rhs : ∫ t in (0 : ℝ)..R, u' t * v t =
      -(1 / (Complex.I * (ω : ℂ))) *
        ∫ t in (0 : ℝ)..R, Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) *
          (unitFilterDensity t : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by simp only [u', v]; ring
  rw [hswap, h, htail_rhs]
  simp [u, v, mul_comm, sub_eq_add_neg, add_assoc]

/-- The boundary term of the half-line integration by parts vanishes as `R → ∞`. -/
private theorem tendsto_cexp_div_mul_unitTail_zero {ω : ℝ} (hω : ω ≠ 0) :
    Tendsto (fun R : ℝ ↦
      (Complex.exp (Complex.I * ((ω * R : ℝ) : ℂ)) / (Complex.I * (ω : ℂ))) * (unitTail R : ℂ))
      atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := exists_pow_mul_abs_unitTail_le 1
  refine squeeze_zero_norm' (a := fun R ↦ (C / |ω|) * (1 + R)⁻¹) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    have hnorm_e : ‖Complex.exp (Complex.I * ((ω * R : ℝ) : ℂ))‖ = 1 := by
      rw [show Complex.I * ((ω * R : ℝ) : ℂ) = ((ω * R : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_div, hnorm_e, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have htail : |unitTail R| ≤ C / (1 + R) := by
      rw [le_div_iff₀ (by linarith : 0 < 1 + R), mul_comm]
      simpa using hC R hR
    calc 1 / |ω| * |unitTail R|
        ≤ 1 / |ω| * (C / (1 + R)) := mul_le_mul_of_nonneg_left htail (by positivity)
      _ = C / |ω| * (1 + R)⁻¹ := by ring
  · simpa using (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_left atTop 1 tendsto_id)).const_mul (C / |ω|)

/-- Half-line integration by parts for `unitFilter` at any nonzero frequency `ω`. -/
private theorem integral_Ioi_cexp_mul_unitFilter {ω : ℝ} (hω : ω ≠ 0) :
    ∫ t in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) * unitFilter t =
      (-(1 / 2 : ℂ) + ∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) * (unitFilterDensity t : ℂ)) / (ω : ℂ) := by
  have hIω : Complex.I * (ω : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hω)
  have hunitInt : Integrable (fun t : ℝ ↦
      Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) * unitFilter t) :=
    integrable_cexp_mul_of_integrable ω
      ((integrable_filter zero_lt_one).congr (.of_forall filter_one))
  have hdensInt : Integrable (fun t : ℝ ↦
      Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) * (unitFilterDensity t : ℂ)) :=
    integrable_cexp_mul_of_integrable ω
      (Complex.ofRealCLM.integrable_comp unitFilterDensity.integrable)
  have hlimL : Tendsto (fun R : ℝ ↦
      ∫ t in (0 : ℝ)..R, Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) * (unitTail t : ℂ))
      atTop (𝓝 (∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) * (unitTail t : ℂ))) := by
    refine MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 ?_ tendsto_id
    have hcongr : EqOn (fun t : ℝ ↦ Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) * unitFilter t)
        (fun t : ℝ ↦ Complex.I *
          (Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) * (unitTail t : ℂ))) (Set.Ioi 0) :=
      fun t ht ↦ by simp [unitFilter, ite_eq_left (mem_Ioi.1 ht)]; ring
    have hI := (hunitInt.integrableOn (s := Set.Ioi 0)).congr_fun hcongr measurableSet_Ioi
    refine IntegrableOn.congr_fun (hI.const_mul Complex.I⁻¹) (fun t _ ↦ ?_) measurableSet_Ioi
    rw [← mul_assoc, inv_mul_cancel₀ Complex.I_ne_zero, one_mul]
  have hlimR := ((tendsto_cexp_div_mul_unitTail_zero hω).sub
      (tendsto_const_nhds (x := (1 / (Complex.I * (ω : ℂ))) * (unitTail 0 : ℂ)))).add
    ((MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0
      hdensInt.integrableOn tendsto_id).const_mul (1 / (Complex.I * (ω : ℂ))))
  have heqIoi : ∫ t in Set.Ioi (0 : ℝ),
      Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) * (unitTail t : ℂ) =
      (-(1 / 2 : ℂ) + ∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) * (unitFilterDensity t : ℂ)) /
        (Complex.I * (ω : ℂ)) := by
    have h := tendsto_nhds_unique hlimL
      (hlimR.congr fun R ↦ (intervalIntegral_cexp_mul_unitTail hω R).symm)
    rw [h, unitTail_zero]
    push_cast
    ring
  have hfold : ∫ t in Set.Ioi (0 : ℝ),
      Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) * unitFilter t =
      Complex.I * ∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) * (unitTail t : ℂ) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      simp [unitFilter, ite_eq_left (mem_Ioi.1 ht)]; ring
  rw [hfold, heqIoi]
  have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hω
  field_simp [hIω, hωC, Complex.I_ne_zero]

/-- Exact formula for the physical-frequency Fourier transform of `unitFilter` away from `0`. -/
theorem physFourier_unitFilter {ω : ℝ} (hω : ω ≠ 0) :
    physFourier unitFilter ω =
      -(1 - physFourier (fun t ↦ (unitFilterDensity t : ℂ)) ω) / (ω : ℂ) := by
  have hunion : (Set.Iio (0 : ℝ) ∪ Set.Ioi 0 : Set ℝ) =ᵐ[volume] Set.univ := by
    refine Filter.Eventually.mono (compl_mem_ae_iff.2 (Real.volume_singleton (a := 0))) ?_
    intro t ht
    exact ⟨fun _ ↦ mem_univ t, fun _ ↦ (lt_or_gt_of_ne ht).imp id id⟩
  have hunitInt : Integrable (fun t : ℝ ↦
      Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) * unitFilter t) :=
    integrable_cexp_mul_of_integrable ω
      ((integrable_filter zero_lt_one).congr (.of_forall filter_one))
  have hdensInt : Integrable (fun t : ℝ ↦
      Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) * (unitFilterDensity t : ℂ)) :=
    integrable_cexp_mul_of_integrable ω
      (Complex.ofRealCLM.integrable_comp unitFilterDensity.integrable)
  have hneg_unit : ∫ t in Set.Iio (0 : ℝ),
      Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) * unitFilter t =
      -(∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (Complex.I * (((-ω) * t : ℝ) : ℂ)) * unitFilter t) := by
    rw [← integral_Iic_eq_integral_Iio, show (0 : ℝ) = -0 by simp, ← integral_comp_neg_Ioi 0,
      ← integral_neg]
    simp only [neg_zero]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      simp only [unitFilter_neg, mul_neg, neg_mul]
  have hneg_dens : ∫ t in Set.Iio (0 : ℝ),
      Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) * (unitFilterDensity t : ℂ) =
      ∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (Complex.I * (((-ω) * t : ℝ) : ℂ)) * (unitFilterDensity t : ℂ) := by
    rw [← integral_Iic_eq_integral_Iio, show (0 : ℝ) = -0 by simp, ← integral_comp_neg_Ioi 0]
    simp only [neg_zero]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      simp only [unitFilterDensity_neg, mul_neg, neg_mul]
  have hdens_split : physFourier (fun t ↦ (unitFilterDensity t : ℂ)) ω =
      (∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (Complex.I * (((-ω) * t : ℝ) : ℂ)) * (unitFilterDensity t : ℂ)) +
      ∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) * (unitFilterDensity t : ℂ) := by
    rw [physFourier_def, ← setIntegral_univ, ← setIntegral_congr_set hunion,
      setIntegral_union (disjoint_left.2 fun _ h1 h2 ↦ (lt_trans h1 h2).false)
        measurableSet_Ioi hdensInt.integrableOn hdensInt.integrableOn, hneg_dens]
  rw [physFourier_def, ← setIntegral_univ, ← setIntegral_congr_set hunion,
    setIntegral_union (disjoint_left.2 fun _ h1 h2 ↦ (lt_trans h1 h2).false)
      measurableSet_Ioi hunitInt.integrableOn hunitInt.integrableOn,
    hneg_unit, integral_Ioi_cexp_mul_unitFilter hω,
    integral_Ioi_cexp_mul_unitFilter (neg_ne_zero.2 hω), hdens_split]
  have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hω
  push_cast
  field_simp [hωC]
  ring

/-- **Exact spectral-flow filter identity.** For `0 < γ` and every frequency `ω` with `γ ≤ |ω|`,
the physical-frequency Fourier transform of `filter γ` equals `-ω⁻¹`. -/
theorem physFourier_filter {γ ω : ℝ} (hγ : 0 < γ) (hω : γ ≤ |ω|) :
    physFourier (filter γ) ω = -(ω : ℂ)⁻¹ := by
  have hω_ne : ω ≠ 0 := fun h ↦ by simp [h] at hω; linarith
  have hdiv_ge : 1 ≤ |ω / γ| := by
    rw [abs_div, abs_of_pos hγ, one_le_div hγ]
    exact hω
  rw [show filter γ = fun t ↦ unitFilter (γ * t) from rfl,
    physFourier_comp_mul unitFilter hγ ω,
    physFourier_unitFilter (div_ne_zero hω_ne hγ.ne'),
    physFourier_unitFilterDensity_eq_zero hdiv_ge]
  have hγC : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hγ.ne'
  have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hω_ne
  push_cast
  field_simp [hγC, hωC]
  ring

end TauCeti.QuantumSpin.SpectralFlow
