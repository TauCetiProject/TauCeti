/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Sign
public import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
public import TauCeti.Analysis.Fourier.PhysicalFrequency
import TauCeti.Analysis.Bochner.Fourier.Nonneg
import TauCeti.Analysis.Distribution.SchwartzSpace.Decay
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.LaplaceTransform.Basic
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Exact spectral-flow filter functions

For `γ > 0`, constructs a purely imaginary, odd, integrable filter
`TauCeti.QuantumSpin.SpectralFlow.filter γ` whose physical-frequency Fourier transform
(`TauCeti.physFourier`)

`TauCeti.physFourier f ω = ∫ t, exp (i ω t) f t`

equals `-1 / ω` whenever `γ ≤ |ω|`, and whose values and tail integrals decay faster than every
negative power of `1 + |t|`. The convention bridges `TauCeti.physFourier_eq_fourierInv` and
`TauCeti.physFourier_eq_fourier` relate `TauCeti.physFourier` explicitly to Mathlib's `+2π`
inverse transform `𝓕⁻` and `-2π` forward transform `𝓕`.

Starting from a real, even, smooth, compactly supported cutoff `χ` equal to `1` near `0` and
supported in `(-1/(2π), 1/(2π))`, its inverse Schwartz Fourier transform `unitFilterDensity` is a
real even Schwartz function of integral `1`. Defining the tail function
`unitTail t = ∫ u in Ioi t, unitFilterDensity u`, the unit-scale filter is

`unitFilter t = i * (sign t / 2 - ∫ u in 0..t, unitFilterDensity u)`

(`unitFilter_eq_I_mul_sign_sub_integral`), and for `γ > 0` the gap-`γ` filter is
`filter γ t = unitFilter (γ * t)`. Integration by parts on `(0, ∞)` and oddness on `(-∞, 0)`
produce the jump at `t = 0` that yields `TauCeti.physFourier (filter γ) ω = -ω⁻¹` for
`γ ≤ |ω|`.

## Main definitions

* `TauCeti.QuantumSpin.SpectralFlow.unitFilterDensity`: the real even Schwartz function `φ` of
  integral `1` whose physical-frequency transform is a smooth even cutoff equal to `1` on
  `[-1/2, 1/2]` and supported in `(-1, 1)`.
* `TauCeti.QuantumSpin.SpectralFlow.unitFilter`: the unit-scale exact spectral-flow filter.
* `TauCeti.QuantumSpin.SpectralFlow.filter`: the gap-`γ` rescaled filter `t ↦ unitFilter (γ * t)`.

## Main results

* `TauCeti.QuantumSpin.SpectralFlow.filter_neg`, `TauCeti.QuantumSpin.SpectralFlow.re_filter`,
  `TauCeti.QuantumSpin.SpectralFlow.star_unitFilter`,
  `TauCeti.QuantumSpin.SpectralFlow.star_filter`: oddness and pure imaginariness of `unitFilter`
  and `filter γ`.
* `TauCeti.QuantumSpin.SpectralFlow.unitFilterDensity_eq` and
  `TauCeti.QuantumSpin.SpectralFlow.ofReal_unitFilterDensity_eq_fourierInv`: defining
  characterization of `unitFilterDensity` as the inverse Schwartz transform of the explicit
  scaled bump function.
* `TauCeti.QuantumSpin.SpectralFlow.exists_pow_mul_norm_filter_le`,
  `TauCeti.QuantumSpin.SpectralFlow.integrable_filter`, and
  `TauCeti.QuantumSpin.SpectralFlow.exists_integral_tail_norm_filter_le`: faster-than-every-power
  pointwise decay, integrability, and tail-integral decay for arbitrary `γ : ℝ`.
* `TauCeti.QuantumSpin.SpectralFlow.physFourier_unitFilterDensity_eq_one` and
  `TauCeti.QuantumSpin.SpectralFlow.physFourier_unitFilterDensity_div_eq_one`: the unit and
  gap-`γ` physical-frequency cutoffs equal `1` on `[-1/2, 1/2]` and `[-γ/2, γ/2]`.
* `TauCeti.QuantumSpin.SpectralFlow.tsupport_physFourier_unitFilterDensity_subset` and
  `TauCeti.QuantumSpin.SpectralFlow.tsupport_physFourier_unitFilterDensity_div_subset`: strict
  topological-support inclusion of the unit and gap-`γ` physical-frequency cutoffs in `(-1, 1)` and
  `(-γ, γ)`.
* `TauCeti.QuantumSpin.SpectralFlow.integral_unitFilter` and
  `TauCeti.QuantumSpin.SpectralFlow.integral_filter`: the Bochner integrals of `unitFilter` and
  `filter γ` vanish (so their zero-frequency physical Fourier transforms vanish by `simp` with
  `TauCeti.physFourier_zero`).
* `TauCeti.QuantumSpin.SpectralFlow.physFourier_filter_of_nonneg` and
  `TauCeti.QuantumSpin.SpectralFlow.physFourier_filter`: the all-frequency formula expressing
  `TauCeti.physFourier (filter γ) ω` in terms of the rescaled cutoff
  `physFourier (fun t ↦ (unitFilterDensity t : ℂ)) (ω / γ)` for `0 ≤ γ`, specializing to `-ω⁻¹`
  for `0 < γ` and `γ ≤ |ω|`.

## References

* S. Bravyi, M. B. Hastings, and S. Michalakis, *Topological quantum order: stability under local
  perturbations*, arXiv:1001.0344v1, Lemma 7.1, (7.2)–(7.8), pp. 34–35, and (7.16), p. 37.
-/

public section

noncomputable section

open Complex MeasureTheory Set Filter
open scoped FourierTransform SchwartzMap Topology

namespace TauCeti.QuantumSpin.SpectralFlow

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
  simp only [unitDensityC, SchwartzMap.fourierInv_coe]
  calc 𝓕⁻ (unitCutoff : ℝ → ℂ) (-t)
      = 𝓕 (unitCutoff : ℝ → ℂ) t := by rw [Real.fourierInv_eq_fourier_neg, neg_neg]
    _ = 𝓕 (fun ξ ↦ unitCutoff (-ξ)) t := congrFun (congrArg 𝓕 (funext unitCutoff_neg).symm) t
    _ = 𝓕⁻ (unitCutoff : ℝ → ℂ) t :=
        (congrFun (Real.fourierInv_eq_fourier_comp_neg _) t).symm

/-- The real even Schwartz density `φ` of integral `1` whose physical-frequency transform is a
smooth even cutoff equal to `1` on `[-1/2, 1/2]` and supported in `(-1, 1)`. -/
def unitFilterDensity : 𝓢(ℝ, ℝ) :=
  SchwartzMap.postcompCLM Complex.reCLM unitDensityC

/-- Defining characterization of `unitFilterDensity` as the real part of the inverse Schwartz
Fourier transform of the explicit low-pass cutoff
`(⟨1 / 2, 3 / 4, _, _⟩ : ContDiffBump (0 : ℝ)).lowPassSchwartz (R := (2 * Real.pi)⁻¹) _`. -/
theorem unitFilterDensity_eq :
    unitFilterDensity =
      SchwartzMap.postcompCLM Complex.reCLM
        (𝓕⁻ ((⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ)).lowPassSchwartz
          (R := (2 * Real.pi)⁻¹) (inv_ne_zero (by positivity)))) := by
  unfold unitFilterDensity unitDensityC unitCutoff unitBump
  rfl

/-- The complexified filter density equals the inverse Schwartz Fourier transform of the explicit
low-pass cutoff. -/
theorem ofReal_unitFilterDensity_eq_fourierInv (t : ℝ) :
    (unitFilterDensity t : ℂ) =
      (𝓕⁻ ((⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ)).lowPassSchwartz
        (R := (2 * Real.pi)⁻¹) (inv_ne_zero (by positivity)))) t := by
  have h := (TauCeti.fourierInv_eq_re_of_map_neg_eq_conj (unitCutoff : ℝ → ℂ)
    (fun ξ ↦ by rw [unitCutoff_neg, unitCutoff_apply]; simp) t).symm
  simpa only [unitFilterDensity, SchwartzMap.postcompCLM_apply, Complex.reCLM_apply,
    unitDensityC, unitCutoff, unitBump, SchwartzMap.fourierInv_coe] using h

/-- The filter density `unitFilterDensity` is even. -/
@[simp]
theorem unitFilterDensity_neg (t : ℝ) : unitFilterDensity (-t) = unitFilterDensity t := by
  have h := congrArg Complex.re (unitDensityC_neg t)
  simpa [unitFilterDensity, SchwartzMap.postcompCLM_apply] using h

/-- The filter density `unitFilterDensity` has total integral `1`. -/
@[simp]
theorem integral_unitFilterDensity : ∫ t : ℝ, unitFilterDensity t = 1 := by
  have hC : ∫ t : ℝ, unitDensityC t = 1 := by
    rw [unitDensityC, SchwartzMap.integral_fourierInv_eq_apply_zero, unitCutoff_zero]
  have h := congrArg Complex.re hC
  rw [← RCLike.re_eq_complex_re, ← RCLike.reCLM_apply (K := ℂ),
    ← ContinuousLinearMap.integral_comp_comm _ unitDensityC.integrable] at h
  simpa [unitFilterDensity, SchwartzMap.postcompCLM_apply] using h

/-- By evenness and total integral `1`, the filter density integrates to `1 / 2` on `(0, ∞)`. -/
@[simp]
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
    funext fun t ↦ by simpa only [unitDensityC, unitCutoff, unitBump] using
      ofReal_unitFilterDensity_eq_fourierInv t
  rw [heq, physFourier_eq_fourier, unitDensityC, ← SchwartzMap.fourier_coe,
    FourierTransform.fourier_fourierInv_eq]
  rw [unitCutoff_neg, unitCutoff_apply, mul_div_cancel₀ _ (by positivity)]

/-- The physical-frequency transform of `unitFilterDensity` equals `1` for `|ω| ≤ 1 / 2`. -/
theorem physFourier_unitFilterDensity_eq_one {ω : ℝ} (hω : |ω| ≤ 1 / 2) :
    physFourier (fun t ↦ (unitFilterDensity t : ℂ)) ω = 1 := by
  rw [physFourier_unitFilterDensity_eq, unitBump.one_of_mem_closedBall]
  · exact Complex.ofReal_one
  · rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    exact hω

/-- The `γ`-rescaled physical-frequency cutoff equals `1` for `|ω| ≤ γ / 2` (including at
`γ = 0`, where `ω = 0`). -/
theorem physFourier_unitFilterDensity_div_eq_one {γ ω : ℝ} (hω : |ω| ≤ γ / 2) :
    physFourier (fun t ↦ (unitFilterDensity t : ℂ)) (ω / γ) = 1 := by
  rcases eq_or_ne γ 0 with rfl | hγ0
  · refine physFourier_unitFilterDensity_eq_one ?_
    simp
  · have hγ : 0 < γ := lt_of_le_of_ne (by linarith [abs_nonneg ω]) hγ0.symm
    refine physFourier_unitFilterDensity_eq_one ?_
    rw [abs_div, abs_of_pos hγ, div_le_iff₀ hγ]
    linarith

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
  dsimp [unitBump] at hω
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

/-! ### The tail function and exact spectral-flow filter -/

/-- The upper tail `t ↦ ∫ u in Ioi t, unitFilterDensity u`. -/
private def unitTail (t : ℝ) : ℝ :=
  ∫ u in Set.Ioi t, unitFilterDensity u

private theorem unitTail_eq_half_sub_intervalIntegral (t : ℝ) :
    unitTail t = 1 / 2 - ∫ u in (0 : ℝ)..t, unitFilterDensity u := by
  have hI : Integrable (unitFilterDensity : ℝ → ℝ) := unitFilterDensity.integrable
  have hadd := intervalIntegral.integral_interval_add_Ioi
    (f := (unitFilterDensity : ℝ → ℝ)) (a := (0 : ℝ)) (b := t) hI.integrableOn hI.integrableOn
  unfold unitTail
  rw [integral_Ioi_unitFilterDensity] at hadd
  linarith

private theorem hasDerivAt_unitTail (t : ℝ) :
    HasDerivAt unitTail (-unitFilterDensity t) t := by
  unfold unitTail
  exact unitFilterDensity.integrable.integrableOn.hasDerivAt_integral_Ioi
    unitFilterDensity.continuous.continuousAt (sub_one_lt t)

private theorem continuous_unitTail : Continuous unitTail :=
  continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_unitTail t).continuousAt

/-- Tail-integral estimate losing one power of `1 + R` from a `(1 + t) ^ (k + 2)` decay bound. -/
private theorem integral_Ioi_norm_le_div_pow {E : Type*} [SeminormedAddCommGroup E]
    {f : ℝ → E} {R D : ℝ} (k : ℕ) (hR : 0 ≤ R)
    (hbound : ∀ t ∈ Set.Ioi R, ‖f t‖ ≤ D * ((1 + t) ^ (k + 2))⁻¹) :
    ∫ t in Set.Ioi R, ‖f t‖ ≤ (D / ((k + 1 : ℕ) : ℝ)) / (1 + R) ^ k := by
  have hD0 : 0 ≤ D :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hbound (R + 1) (lt_add_one R)))
      (by positivity)
  refine (TauCeti.integral_Ioi_norm_le_of_le_inv_one_add_pow k (by linarith)
    (ae_restrict_of_forall_mem measurableSet_Ioi hbound)).trans ?_
  rw [pow_succ, ← mul_assoc, div_mul_eq_div_div, div_mul_eq_div_div]
  exact div_le_self (by positivity) (by linarith)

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
  have htail : |unitTail t| ≤ (D / ((k + 1 : ℕ) : ℝ)) / (1 + t) ^ k := by
    unfold unitTail
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans (integral_Ioi_norm_le_div_pow k ht hbound)
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity : 0 < (1 + t) ^ k)).1 htail

/-- The unit-scale exact spectral-flow filter `F₁`: purely imaginary, odd, integrable, with
superpolynomial decay and `TauCeti.physFourier unitFilter ω = -ω⁻¹` for `1 ≤ |ω|`. -/
def unitFilter (t : ℝ) : ℂ :=
  if 0 < t then Complex.I * (unitTail t : ℂ)
  else if t < 0 then -Complex.I * (unitTail (-t) : ℂ)
  else 0

private theorem unitFilter_of_pos {t : ℝ} (ht : 0 < t) :
    unitFilter t = Complex.I * (unitTail t : ℂ) := by
  simp [unitFilter, ht]

private theorem unitFilter_of_neg {t : ℝ} (ht : t < 0) :
    unitFilter t = -Complex.I * (unitTail (-t) : ℂ) := by
  simp [unitFilter, not_lt_of_gt ht, ht]

/-- The gap-`γ` rescaled exact spectral-flow filter `t ↦ unitFilter (γ * t)`. -/
def filter (γ t : ℝ) : ℂ :=
  unitFilter (γ * t)

theorem filter_def (γ t : ℝ) : filter γ t = unitFilter (γ * t) := (rfl)

@[simp]
theorem filter_one : filter 1 = unitFilter :=
  funext fun t ↦ by simp [filter_def]

/-- Expression of `unitFilter` in terms of `Real.sign` and the primitive of `unitFilterDensity`. -/
theorem unitFilter_eq_I_mul_sign_sub_integral (t : ℝ) :
    unitFilter t =
      Complex.I * (((Real.sign t / 2 - ∫ u in (0 : ℝ)..t, unitFilterDensity u : ℝ) : ℂ)) := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [unitFilter_of_neg ht, Real.sign_of_neg ht,
      unitTail_eq_half_sub_intervalIntegral (-t),
      intervalIntegral.integral_zero_neg_of_even (.of_forall unitFilterDensity_neg) t]
    push_cast
    ring
  · simp [unitFilter, Real.sign_zero]
  · rw [unitFilter_of_pos ht, Real.sign_of_pos ht, unitTail_eq_half_sub_intervalIntegral t]

/-- `unitFilter` is odd. -/
@[simp]
theorem unitFilter_neg (t : ℝ) : unitFilter (-t) = -unitFilter t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [unitFilter_of_pos (neg_pos.2 ht), unitFilter_of_neg ht]
    ring
  · simp [unitFilter]
  · rw [unitFilter_of_neg (neg_neg_of_pos ht), unitFilter_of_pos ht]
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

/-- `unitFilter` takes skew-adjoint scalar values (`star (unitFilter t) = -unitFilter t`). -/
@[simp]
theorem star_unitFilter (t : ℝ) : star (unitFilter t) = -unitFilter t := by
  apply Complex.ext <;> simp [re_unitFilter]

/-- `filter γ` takes skew-adjoint scalar values (`star (filter γ t) = -filter γ t`). -/
@[simp]
theorem star_filter (γ t : ℝ) : star (filter γ t) = -filter γ t :=
  star_unitFilter (γ * t)

/-- `unitFilter` is Borel measurable. -/
theorem measurable_unitFilter : Measurable unitFilter := by
  unfold unitFilter
  refine Measurable.ite (measurableSet_lt measurable_const measurable_id) (measurable_const.mul
    (Complex.continuous_ofReal.measurable.comp continuous_unitTail.measurable)) ?_
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) (measurable_const.mul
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
  · rw [ite_eq_right ht.ne, unitFilter_of_neg ht, abs_of_neg ht]
    simp
  · simp [unitFilter]
  · rw [ite_eq_right ht.ne', unitFilter_of_pos ht, abs_of_pos ht]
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

/-- Superpolynomial pointwise decay of `filter γ` for arbitrary `γ : ℝ`. -/
theorem exists_pow_mul_norm_filter_le (γ : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, (1 + |t|) ^ k * ‖filter γ t‖ ≤ C := by
  rcases eq_or_ne γ 0 with rfl | hγ0
  · exact ⟨0, le_rfl, fun t ↦ by simp [filter_def]⟩
  have _ : 0 < |γ| := abs_pos.2 hγ0
  obtain ⟨C₀, hC₀, hbound⟩ := exists_pow_mul_norm_unitFilter_le k
  set m : ℝ := min 1 |γ|
  refine ⟨C₀ / m ^ k, div_nonneg hC₀ (by positivity), fun t ↦ ?_⟩
  have hscale : m * (1 + |t|) ≤ 1 + |γ * t| := by
    rw [abs_mul]
    nlinarith [min_le_left (1 : ℝ) |γ|, min_le_right (1 : ℝ) |γ|, abs_nonneg t]
  have hpow : m ^ k * (1 + |t|) ^ k ≤ (1 + |γ * t|) ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hscale k
  rw [filter_def, le_div_iff₀ (by positivity)]
  calc (1 + |t|) ^ k * ‖unitFilter (γ * t)‖ * m ^ k
      = (m ^ k * (1 + |t|) ^ k) * ‖unitFilter (γ * t)‖ := by ring
    _ ≤ (1 + |γ * t|) ^ k * ‖unitFilter (γ * t)‖ :=
        mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ ≤ C₀ := hbound (γ * t)

/-- `filter γ` is integrable for every `γ : ℝ`. -/
theorem integrable_filter (γ : ℝ) : Integrable (filter γ) := by
  obtain ⟨C, _, hC⟩ := exists_pow_mul_norm_filter_le γ 2
  have huniv : Integrable (fun t : ℝ ↦ (1 + |t|) ^ (-(2 : ℝ))) := by
    simpa [Real.norm_eq_abs] using integrable_one_add_norm (E := ℝ) (r := 2) (by simp)
  refine (huniv.const_mul C).mono' (aestronglyMeasurable_filter γ) (.of_forall fun t ↦ ?_)
  have hpos : 0 < (1 + |t|) ^ 2 := by positivity
  rw [show (1 + |t|) ^ (-(2 : ℝ)) = ((1 + |t|) ^ 2)⁻¹ by
      rw [Real.rpow_neg (by positivity)]; norm_cast,
    ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
  exact hC t

/-- Superpolynomial decay of the tail integral `∫_{|t| > R} ‖filter γ t‖ dt` for arbitrary
`γ : ℝ`. -/
theorem exists_integral_tail_norm_filter_le (γ : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 ≤ R →
      ∫ t in {t : ℝ | R < |t|}, ‖filter γ t‖ ≤ C / (1 + R) ^ k := by
  open scoped Pointwise in
  obtain ⟨D, hD0, hD⟩ := exists_pow_mul_norm_filter_le γ (k + 2)
  refine ⟨2 * D / ((k + 1 : ℕ) : ℝ), div_nonneg (by positivity) (by positivity), fun R hR ↦ ?_⟩
  have hset : {t : ℝ | R < |t|} = Set.Ioi R ∪ -Set.Ioi R := by
    ext t
    simp only [mem_ofPred_eq, mem_union, mem_Ioi, Set.mem_neg, lt_abs]
  have hdisj : Disjoint (Set.Ioi R) (-Set.Ioi R) :=
    disjoint_left.2 fun t h1 h2 ↦ by
      have ht1 : R < t := h1
      have ht2 : R < -t := h2
      linarith
  rw [hset, MeasureTheory.setIntegral_union_neg_eq_setIntegral_add_comp_neg measurableSet_Ioi hdisj
      (integrable_filter γ).norm.integrableOn]
  have hsymm : ∫ t in Set.Ioi R, (‖filter γ t‖ + ‖filter γ (-t)‖) =
      2 * ∫ t in Set.Ioi R, ‖filter γ t‖ := by
    simp only [filter_neg, norm_neg, ← two_mul, integral_const_mul]
  rw [hsymm]
  have hbound : ∀ t ∈ Set.Ioi R, ‖filter γ t‖ ≤ D * ((1 + t) ^ (k + 2))⁻¹ := by
    intro t ht
    have ht0 : 0 ≤ t := le_trans hR (le_of_lt ht)
    have hpos : 0 < (1 + t) ^ (k + 2) := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
    simpa [abs_of_nonneg ht0] using hD t
  have hIoi : ∫ t in Set.Ioi R, ‖filter γ t‖ ≤ (D / ((k + 1 : ℕ) : ℝ)) / (1 + R) ^ k :=
    integral_Ioi_norm_le_div_pow k hR hbound
  have hrhs : 2 * (D / ((k + 1 : ℕ) : ℝ) / (1 + R) ^ k) =
      2 * D / ((k + 1 : ℕ) : ℝ) / (1 + R) ^ k := by ring
  linarith

/-! ### Physical-frequency Fourier transform of the filter -/

/-- Half-line integration by parts for `unitFilter` at any nonzero frequency `ω`, derived from
`TauCeti.hasLaplace_deriv` applied to `unitTail` at `s = -I * ω`. -/
private theorem integral_Ioi_cexp_mul_unitFilter {ω : ℝ} (hω : ω ≠ 0) :
    ∫ t in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) * unitFilter t =
      (-(1 / 2 : ℂ) + ∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) * (unitFilterDensity t : ℂ)) / (ω : ℂ) := by
  let f : ℝ → ℂ := fun t ↦ (unitTail t : ℂ)
  let f' : ℝ → ℂ := fun t ↦ -(unitFilterDensity t : ℂ)
  let s : ℂ := -(Complex.I * (ω : ℂ))
  have hexp (t : ℝ) : Complex.exp (-s * (t : ℂ)) = Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) := by
    congr 1; simp only [s, Complex.ofReal_mul]; ring
  have hunit_on : IntegrableOn (fun t : ℝ ↦
      Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) * unitFilter t) (Set.Ioi 0) :=
    ((integrable_cexp_smul_iff ω).2 (filter_one ▸ integrable_filter 1)).integrableOn
  have hf_int : Integrable (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) • f t)
      (volume.restrict (Set.Ioi 0)) :=
    (hunit_on.integrable.const_mul (-Complex.I)).congr <|
      ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        simp only [smul_eq_mul, hexp, f, unitFilter_of_pos (mem_Ioi.1 ht)]
        linear_combination (unitTail t : ℂ) *
          Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) * (by simp : -Complex.I * Complex.I = 1)
  have hf'_int : Integrable (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) • f' t)
      (volume.restrict (Set.Ioi 0)) :=
    ((integrable_cexp_smul_iff ω).2
      (Complex.ofRealCLM.integrable_comp unitFilterDensity.integrable)).integrableOn.neg.congr_fun
      (fun t _ ↦ by simp only [Pi.neg_apply, smul_eq_mul, hexp, f', mul_neg,
        Complex.ofRealCLM_apply]) measurableSet_Ioi
  have hlap := TauCeti.hasLaplace_deriv
    (Complex.continuous_ofReal.comp continuous_unitTail).continuousAt.continuousWithinAt
    (fun t _ ↦ by simpa [f, f', Function.comp_def] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_unitTail t))
    hf_int.hasLaplace hf'_int
  have hdens_eq : ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) • f' t =
      -∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) * (unitFilterDensity t : ℂ) := by
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      simp only [smul_eq_mul, hexp, f', mul_neg]
  have hunit_eq : ∫ t in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) *
      unitFilter t = Complex.I * ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) • f t := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      simp only [smul_eq_mul, hexp, f, unitFilter_of_pos (mem_Ioi.1 ht)]; ring
  have hlhs := hlap.integral_eq
  rw [show (Complex.ofReal ∘ unitTail) 0 = (1 / 2 : ℂ) by simp [unitTail], smul_eq_mul] at hlhs
  have hs : s = -(Complex.I * (ω : ℂ)) := rfl
  rw [hunit_eq, eq_div_iff (Complex.ofReal_ne_zero.2 hω)]
  linear_combination hlhs - hdens_eq +
    (∫ t in Set.Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) • f t) * hs

/-- The Bochner integral of the odd filter `unitFilter` vanishes. -/
@[simp]
theorem integral_unitFilter : ∫ t : ℝ, unitFilter t = 0 :=
  MeasureTheory.integral_eq_zero_of_odd (.of_forall unitFilter_neg)

/-- The Bochner integral of the odd filter `filter γ` vanishes. -/
@[simp]
theorem integral_filter (γ : ℝ) : ∫ t : ℝ, filter γ t = 0 :=
  MeasureTheory.integral_eq_zero_of_odd (.of_forall (filter_neg γ))

/-- Exact formula for the physical-frequency Fourier transform of `unitFilter`, valid for all
`ω : ℝ` (including `ω = 0`, where both sides vanish). -/
theorem physFourier_unitFilter (ω : ℝ) :
    physFourier unitFilter ω =
      -(1 - physFourier (fun t ↦ (unitFilterDensity t : ℂ)) ω) / (ω : ℂ) := by
  rcases eq_or_ne ω 0 with rfl | hω
  · simp
  have hunit_split :=
    TauCeti.physFourier_eq_integral_Ioi_add_smul (f := unitFilter) (s := -1)
      (.of_forall fun t ↦ by simp [unitFilter_neg]) ω
  have hdens_split :=
    TauCeti.physFourier_eq_integral_Ioi_add_smul
      (f := fun t ↦ (unitFilterDensity t : ℂ)) (s := 1)
      (.of_forall fun t ↦ by simp [unitFilterDensity_neg]) ω
  simp only [smul_eq_mul, neg_one_mul, one_mul, ← sub_eq_add_neg] at hunit_split hdens_split
  rw [hunit_split, integral_Ioi_cexp_mul_unitFilter hω,
    integral_Ioi_cexp_mul_unitFilter (neg_ne_zero.2 hω), hdens_split]
  have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hω
  push_cast
  field_simp [hωC]
  ring

/-- Exact formula for the physical-frequency Fourier transform of `filter γ`, valid for all
`0 ≤ γ` and all `ω : ℝ` (including `γ = 0` and `ω = 0`, where both sides vanish). -/
theorem physFourier_filter_of_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (ω : ℝ) :
    physFourier (filter γ) ω =
      -(1 - physFourier (fun t ↦ (unitFilterDensity t : ℂ)) (ω / γ)) / (ω : ℂ) := by
  rcases hγ.eq_or_lt with rfl | hγ
  · have hzero : filter 0 = fun _ ↦ 0 := funext fun t ↦ by simp [filter_def]
    rw [hzero, div_zero, physFourier_unitFilterDensity_eq_one (by norm_num : |(0 : ℝ)| ≤ 1 / 2)]
    simp [physFourier_def]
  · rcases eq_or_ne ω 0 with rfl | hω
    · simp
    have hfeq : filter γ = fun t ↦ unitFilter (γ * t) := funext (filter_def γ)
    rw [hfeq, physFourier_comp_mul unitFilter γ ω, abs_of_pos hγ, Complex.real_smul,
      physFourier_unitFilter (ω / γ)]
    have hγC : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hγ.ne'
    have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hω
    push_cast
    field_simp [hγC, hωC]

/-- **Exact spectral-flow filter identity.** For `0 < γ` and every frequency `ω` with `γ ≤ |ω|`,
the physical-frequency Fourier transform of `filter γ` equals `-ω⁻¹`. -/
theorem physFourier_filter {γ ω : ℝ} (hγ : 0 < γ) (hω : γ ≤ |ω|) :
    physFourier (filter γ) ω = -(ω : ℂ)⁻¹ := by
  have hdiv_ge : 1 ≤ |ω / γ| := by
    rw [abs_div, abs_of_pos hγ, one_le_div hγ]
    exact hω
  rw [physFourier_filter_of_nonneg hγ.le ω, physFourier_unitFilterDensity_eq_zero hdiv_ge,
    sub_zero, neg_div, one_div]

end TauCeti.QuantumSpin.SpectralFlow
