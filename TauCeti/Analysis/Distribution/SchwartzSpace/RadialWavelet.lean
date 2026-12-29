/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Bochner.Fourier.Nonneg
import TauCeti.Analysis.Calculus.BumpFunction.Radial
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.NormalizedDilation
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Analysis.SpecialFunctions.SmoothTransition.Radial
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# Radial Schwartz bumps and continuous Calderón wavelets

On a finite-dimensional real inner product space `V`, we construct a choice of two radial Schwartz
functions used in continuous Littlewood–Paley and Calderón reproducing decompositions. The
bump is chosen via `Exists.choose`, so downstream code should rely only on the properties stated
below, not on the specific definitions:

* `TauCeti.normalizedRadialBump`: a real-valued, nonnegative, radial, compactly supported smooth
  bump `φ ∈ 𝓢(V, ℂ)` with `∫ φ = 1`, `Function.support φ = ball 0 (1 / 2)`, and
  `tsupport φ ⊆ closedBall 0 (1 / 2)`.
* `TauCeti.calderonWavelet`: a real-valued, radial Schwartz function `ψ ∈ 𝓢(V, ℂ)` whose Fourier
  transform `𝓕 ψ` is real-valued, nonnegative, radial, supported in the annulus
  `{ξ | 1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2}`, and satisfies the continuous Calderón reproducing normalization
  `∫ t in Ioi 0, (𝓕 ψ (t • ξ)) ^ 2 / t = 1` for every `ξ ≠ 0`; in particular `∫ ψ = 0`.

Dilating the bump gives, for every `r > 0`, a Schwartz function with integral `1` and topological
support in `closedBall 0 r` (`TauCeti.exists_integral_eq_one_and_tsupport_subset_closedBall`).

## References

* G. David and J.-L. Journé, *A boundedness criterion for generalized Calderón–Zygmund operators*,
  Ann. of Math. **120** (1984), 371–397.
* E. M. Stein, *Harmonic Analysis*, Chapter VII, §3.
-/

public section

open MeasureTheory Metric Set SchwartzMap
open scoped ContDiff FourierTransform RealInnerProductSpace

namespace TauCeti

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The real-valued smooth radial mollifier on `ball (0 : V) (1 / 2)` chosen from
`Measure.exists_contDiff_radial_mollifier`. -/
private noncomputable def radialBumpProfile : V → ℝ :=
  (Measure.exists_contDiff_radial_mollifier (volume : Measure V)
    (by norm_num : (0 : ℝ) < 1 / 2)).choose

/-- Specification of `radialBumpProfile V`. -/
private theorem radialBumpProfile_spec :
    ContDiff ℝ ∞ (radialBumpProfile V) ∧ (radialBumpProfile V).IsRadial ∧
      (∀ y, 0 ≤ radialBumpProfile V y) ∧ ∫ y, radialBumpProfile V y = 1 ∧
      Function.support (radialBumpProfile V) = ball (0 : V) (1 / 2) ∧
      HasCompactSupport (radialBumpProfile V) :=
  (Measure.exists_contDiff_radial_mollifier (volume : Measure V)
    (by norm_num : (0 : ℝ) < 1 / 2)).choose_spec

private theorem radialBumpProfile_contDiff : ContDiff ℝ ∞ (radialBumpProfile V) := by
  obtain ⟨hcd, -, -, -, -, -⟩ := radialBumpProfile_spec V
  exact hcd

private theorem radialBumpProfile_hasCompactSupport :
    HasCompactSupport (radialBumpProfile V) := by
  obtain ⟨-, -, -, -, -, hcomp⟩ := radialBumpProfile_spec V
  exact hcomp

/-- A real-valued, nonnegative, radial, compactly supported smooth bump `φ ∈ 𝓢(V, ℂ)` with
`∫ φ = 1`, `Function.support φ = ball 0 (1 / 2)`, and `tsupport φ ⊆ closedBall 0 (1 / 2)`. -/
noncomputable def normalizedRadialBump : 𝓢(V, ℂ) :=
  ((radialBumpProfile_hasCompactSupport V).comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (radialBumpProfile_contDiff V))

variable {V}

/-- Evaluation of `normalizedRadialBump V` in terms of `radialBumpProfile V`. -/
private theorem normalizedRadialBump_apply (x : V) :
    normalizedRadialBump V x = (radialBumpProfile V x : ℂ) := rfl

/-- `normalizedRadialBump V` is radial. -/
theorem isRadial_normalizedRadialBump : (normalizedRadialBump V : V → ℂ).IsRadial := by
  obtain ⟨-, hrad, -, -, -, -⟩ := radialBumpProfile_spec V
  intro x y hxy
  simp only [normalizedRadialBump_apply, hrad hxy]

/-- `normalizedRadialBump V` is even. -/
@[simp]
theorem normalizedRadialBump_neg (x : V) :
    normalizedRadialBump V (-x) = normalizedRadialBump V x :=
  isRadial_normalizedRadialBump.even x

/-- `normalizedRadialBump V` is real-valued. -/
@[simp]
theorem im_normalizedRadialBump (x : V) : (normalizedRadialBump V x).im = 0 := by
  simp [normalizedRadialBump_apply]

/-- `normalizedRadialBump V` is nonnegative. -/
theorem re_normalizedRadialBump_nonneg (x : V) : 0 ≤ (normalizedRadialBump V x).re := by
  obtain ⟨-, -, hnn, -, -, -⟩ := radialBumpProfile_spec V
  simpa [normalizedRadialBump_apply] using hnn x

/-- `normalizedRadialBump V` has exact support `ball 0 (1 / 2)`. -/
theorem support_normalizedRadialBump :
    Function.support (normalizedRadialBump V) = ball (0 : V) (1 / 2) := by
  obtain ⟨-, -, -, -, hsupp, -⟩ := radialBumpProfile_spec V
  rw [← hsupp]
  ext x
  simp [Function.mem_support, normalizedRadialBump_apply]

/-- `normalizedRadialBump V` has topological support contained in `closedBall 0 (1 / 2)`. -/
theorem tsupport_normalizedRadialBump_subset_closedBall :
    tsupport (normalizedRadialBump V) ⊆ closedBall (0 : V) (1 / 2) := by
  rw [tsupport, support_normalizedRadialBump, closure_ball (0 : V) (by norm_num)]

/-- `normalizedRadialBump V` has compact support. -/
theorem hasCompactSupport_normalizedRadialBump : HasCompactSupport (normalizedRadialBump V) := by
  obtain ⟨-, -, -, -, -, hcomp⟩ := radialBumpProfile_spec V
  have h : (normalizedRadialBump V : V → ℂ) = Complex.ofReal ∘ radialBumpProfile V :=
    funext normalizedRadialBump_apply
  rw [h]
  exact hcomp.comp_left Complex.ofReal_zero

/-- `normalizedRadialBump V` has integral `1`. -/
theorem integral_normalizedRadialBump : ∫ x : V, normalizedRadialBump V x = 1 := by
  obtain ⟨-, -, -, hint, -, -⟩ := radialBumpProfile_spec V
  simp_rw [normalizedRadialBump_apply]
  rw [integral_complex_ofReal, hint, Complex.ofReal_one]

/-- For every `r > 0` there is a Schwartz function with integral `1` and topological support in
`closedBall 0 r`. -/
theorem exists_integral_eq_one_and_tsupport_subset_closedBall {r : ℝ} (hr : 0 < r) :
    ∃ φ : 𝓢(V, ℂ), ∫ x, φ x = 1 ∧ tsupport φ ⊆ closedBall 0 r := by
  have hr' : r⁻¹ ≠ 0 := by positivity
  refine ⟨|r⁻¹ ^ Module.finrank ℝ V| • (normalizedRadialBump V).dilate hr', ?_, ?_⟩
  · rw [SchwartzMap.integral_abs_pow_finrank_smul_dilate, integral_normalizedRadialBump]
  · have h := tsupport_comp_inv_smul_sub_subset_closedBall
      (tsupport_normalizedRadialBump_subset_closedBall (V := V)) hr 0
    simp only [sub_zero] at h
    rw [← SchwartzMap.coe_dilate _ hr'] at h
    refine (tsupport_smul_subset_right (fun _ ↦ |r⁻¹ ^ Module.finrank ℝ V|)
      ⇑((normalizedRadialBump V).dilate hr')).trans (h.trans ?_)
    exact closedBall_subset_closedBall (by linarith)

/-- The unnormalized even 1D radial profile, with support contained in
`{s | 1 / 2 ≤ |s| ∧ |s| ≤ 2}`. -/
private noncomputable def calderonProfile (s : ℝ) : ℝ :=
  Real.smoothTransition (-1 + 4 * s ^ 2) * Real.smoothTransition (4 + (-1) * s ^ 2)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The radial profile `ξ ↦ calderonProfile ‖ξ‖` has topological support in the annulus
`{ξ | 1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2}`. -/
private theorem tsupport_calderonProfile_norm_subset :
    tsupport (fun ξ : V ↦ calderonProfile ‖ξ‖) ⊆ {ξ : V | 1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2} := by
  have heq : (fun ξ : V ↦ calderonProfile ‖ξ‖) =
      (fun ξ : V ↦ Real.smoothTransition (-1 + 4 * ‖ξ - 0‖ ^ 2)) *
        (fun ξ : V ↦ Real.smoothTransition (4 + (-1) * ‖ξ - 0‖ ^ 2)) := by
    ext ξ
    simp [calderonProfile]
  rw [heq]
  intro ξ hξ
  have h1 := Real.smoothTransition.tsupport_add_mul_norm_sub_sq_subset (0 : V) (-1) 4
    (tsupport_mul_subset_left hξ)
  have h2 := Real.smoothTransition.tsupport_add_mul_norm_sub_sq_subset (0 : V) 4 (-1)
    (tsupport_mul_subset_right hξ)
  simp only [mem_ofPred_eq, sub_zero, neg_mul, one_mul] at h1 h2
  exact ⟨by nlinarith [norm_nonneg ξ], by nlinarith [norm_nonneg ξ]⟩

/-- The 1D Calderón normalization constant `∫ s in Ioi 0, calderonProfile s ^ 2 / s`. -/
private noncomputable def calderonConst : ℝ :=
  ∫ s in Ioi (0 : ℝ), calderonProfile s ^ 2 / s

/-- `s ↦ calderonProfile s ^ 2 / s` is integrable on `Ioi 0`. -/
private theorem integrableOn_calderonProfile_sq_div :
    IntegrableOn (fun s : ℝ ↦ calderonProfile s ^ 2 / s) (Ioi 0) := by
  have hint_Icc : IntegrableOn (fun s : ℝ ↦ calderonProfile s ^ 2 / s) (Icc (1 / 2) 2) :=
    ((((Real.smoothTransition.continuous.comp (by fun_prop)).mul
      (Real.smoothTransition.continuous.comp (by fun_prop))).pow 2).continuousOn.div
      continuousOn_id fun s hs ↦ by simp only [id_eq]; linarith [hs.1]).integrableOn_Icc
  refine hint_Icc.of_forall_sdiff_eq_zero measurableSet_Ioi fun s ⟨hs0, hs⟩ ↦ ?_
  have hnot : s ∉ tsupport (fun t : ℝ ↦ calderonProfile ‖t‖) := fun hmem ↦ by
    have hsub := tsupport_calderonProfile_norm_subset (V := ℝ) hmem
    simp only [mem_ofPred_eq, Real.norm_of_nonneg (le_of_lt hs0)] at hsub
    exact hs hsub
  have hzero : calderonProfile s = 0 := by
    simpa [Real.norm_of_nonneg (le_of_lt hs0)] using image_eq_zero_of_notMem_tsupport hnot
  simp [hzero]

/-- The Calderón normalization constant `calderonConst` is strictly positive. -/
private theorem calderonConst_pos : 0 < calderonConst := by
  have hcont : ContinuousOn (fun s : ℝ ↦ calderonProfile s ^ 2 / s) (Ioi 0) :=
    ((((Real.smoothTransition.continuous.comp (by fun_prop)).mul
      (Real.smoothTransition.continuous.comp (by fun_prop))).pow 2).continuousOn.div
      continuousOn_id fun s hs ↦ ne_of_gt hs)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun s ↦ calderonProfile s ^ 2 / s :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ div_nonneg (sq_nonneg _) (le_of_lt hs)
  have h1 : calderonProfile 1 = 1 := by
    rw [calderonProfile,
      Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ -1 + 4 * 1 ^ 2),
      Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 4 + (-1) * 1 ^ 2), mul_one]
  exact (hcont.continuousWithinAt (mem_Ioi.mpr zero_lt_one)).setIntegral_pos_of_mem_closure_interior
    integrableOn_calderonProfile_sq_div hnn
    (subset_closure (by rw [isOpen_Ioi.interior_eq]; exact zero_lt_one)) (by simp [h1])

/-- The normalized radial frequency cutoff supported in `{ξ | 1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2}`. -/
private noncomputable def calderonWaveletFreq (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] : 𝓢(V, ℂ) :=
  let u : V → ℝ := fun ξ ↦ calderonProfile ‖ξ‖
  have hu_cd : ContDiff ℝ ∞ u := by
    have heq : u = (fun ξ : V ↦ Real.smoothTransition (-1 + 4 * ‖ξ - 0‖ ^ 2)) *
        (fun ξ : V ↦ Real.smoothTransition (4 + (-1) * ‖ξ - 0‖ ^ 2)) := by
      ext ξ
      simp [u, calderonProfile]
    rw [heq]
    exact (Real.smoothTransition.contDiff_add_mul_norm_sub_sq 0 (-1) 4).mul
      (Real.smoothTransition.contDiff_add_mul_norm_sub_sq 0 4 (-1))
  have hu_tsupp : tsupport u ⊆ closedBall (0 : V) 2 :=
    (tsupport_calderonProfile_norm_subset (V := V)).trans fun _ hξ ↦
      mem_closedBall_zero_iff.mpr hξ.2
  have hu_comp : HasCompactSupport u :=
    (isCompact_closedBall (0 : V) 2).of_isClosed_subset (isClosed_tsupport _) hu_tsupp
  have hcomp : HasCompactSupport (fun ξ ↦ (Real.sqrt calderonConst)⁻¹ * u ξ) := hu_comp.mul_left
  (hcomp.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hu_cd))

omit [MeasurableSpace V] [BorelSpace V] in
/-- Evaluation of `calderonWaveletFreq V` in terms of `calderonProfile` and `calderonConst`. -/
private theorem calderonWaveletFreq_apply (ξ : V) :
    calderonWaveletFreq V ξ =
      (((Real.sqrt calderonConst)⁻¹ * calderonProfile ‖ξ‖ : ℝ) : ℂ) := rfl

variable (V) in
/-- A real-valued, radial Schwartz wavelet `ψ ∈ 𝓢(V, ℂ)` whose Fourier transform is real-valued,
nonnegative, radial, supported in `{ξ | 1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2}`, and satisfies the continuous
Calderón reproducing normalization `∫_0^∞ (𝓕 ψ (t • ξ)) ^ 2 dt / t = 1` for every `ξ ≠ 0`. -/
noncomputable def calderonWavelet : 𝓢(V, ℂ) :=
  𝓕⁻ (calderonWaveletFreq V)

/-- `𝓕 (calderonWavelet V)` is radial. -/
theorem isRadial_fourier_calderonWavelet :
    ((𝓕 (calderonWavelet V) : 𝓢(V, ℂ)) : V → ℂ).IsRadial := by
  intro ξ η hξη
  simp [calderonWavelet, calderonWaveletFreq_apply, hξη]

/-- `𝓕 (calderonWavelet V)` is real-valued. -/
@[simp]
theorem im_fourier_calderonWavelet (ξ : V) : (𝓕 (calderonWavelet V) ξ).im = 0 := by
  simp [calderonWavelet, calderonWaveletFreq_apply]

/-- `𝓕 (calderonWavelet V)` is nonnegative. -/
theorem re_fourier_calderonWavelet_nonneg (ξ : V) : 0 ≤ (𝓕 (calderonWavelet V) ξ).re := by
  rw [calderonWavelet, FourierInvPair.fourier_fourierInv_eq, calderonWaveletFreq_apply,
    Complex.ofReal_re, calderonProfile]
  exact mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))
    (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))

/-- `calderonWavelet V` is radial. -/
theorem isRadial_calderonWavelet : (calderonWavelet V : V → ℂ).IsRadial := by
  have h : (calderonWaveletFreq V : V → ℂ).IsRadial := by
    simpa only [calderonWavelet, FourierInvPair.fourier_fourierInv_eq] using
      (isRadial_fourier_calderonWavelet (V := V))
  simpa only [calderonWavelet, SchwartzMap.fourierInv_coe] using h.fourierInv

/-- `calderonWavelet V` is even. -/
@[simp]
theorem calderonWavelet_neg (x : V) : calderonWavelet V (-x) = calderonWavelet V x :=
  isRadial_calderonWavelet.even x

/-- `calderonWavelet V` is real-valued. -/
@[simp]
theorem im_calderonWavelet (x : V) : (calderonWavelet V x).im = 0 := by
  rw [calderonWavelet, SchwartzMap.fourierInv_coe,
    fourierInv_eq_re_of_map_neg_eq_conj _ (fun ξ ↦ by simp [calderonWaveletFreq_apply]) x]
  exact Complex.ofReal_im _

/-- `𝓕 (calderonWavelet V)` has topological support in the annulus
`{ξ | 1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2}`. -/
theorem tsupport_fourier_calderonWavelet_subset :
    tsupport (𝓕 (calderonWavelet V) : 𝓢(V, ℂ)) ⊆ {ξ : V | 1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2} := by
  rw [calderonWavelet, FourierInvPair.fourier_fourierInv_eq]
  have hfun : (calderonWaveletFreq V : V → ℂ) =
      Complex.ofReal ∘ fun ξ ↦ (Real.sqrt calderonConst)⁻¹ * calderonProfile ‖ξ‖ :=
    funext calderonWaveletFreq_apply
  rw [hfun]
  exact (tsupport_comp_subset Complex.ofReal_zero _).trans
    (tsupport_mul_subset_right.trans tsupport_calderonProfile_norm_subset)

/-- `calderonWavelet V` satisfies the continuous Calderón reproducing normalization
`∫ t in Ioi 0, (𝓕 (calderonWavelet V) (t • ξ)) ^ 2 / t = 1` for every `ξ ≠ 0`. -/
theorem integral_fourier_calderonWavelet_sq_div {ξ : V} (hξ : ξ ≠ 0) :
    ∫ t in Ioi (0 : ℝ), (𝓕 (calderonWavelet V) (t • ξ)) ^ 2 / (t : ℂ) = 1 := by
  rw [calderonWavelet, FourierInvPair.fourier_fourierInv_eq]
  have hnorm : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hscale : ∫ t in Ioi (0 : ℝ), calderonProfile (t * ‖ξ‖) ^ 2 / t = calderonConst := by
    have h := integral_comp_mul_right_Ioi' (fun s : ℝ ↦ calderonProfile s ^ 2 / s) 0 hnorm
    rw [zero_mul, smul_eq_mul, ← integral_const_mul] at h
    refine (setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_).trans h
    field_simp [hnorm.ne', ne_of_gt ht]
  have heq : ∀ t ∈ Ioi (0 : ℝ), (calderonWaveletFreq V (t • ξ)) ^ 2 / (t : ℂ) =
      ((((Real.sqrt calderonConst)⁻¹ ^ 2 * (calderonProfile (t * ‖ξ‖) ^ 2 / t)) : ℝ) : ℂ) :=
    fun t ht ↦ by
      rw [calderonWaveletFreq_apply, norm_smul, Real.norm_of_nonneg (le_of_lt ht)]
      push_cast; ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_complex_ofReal, integral_const_mul,
    hscale]
  simp [Real.sq_sqrt calderonConst_pos.le, calderonConst_pos.ne']

/-- `calderonWavelet V` has integral `0`. -/
theorem integral_calderonWavelet : ∫ x : V, calderonWavelet V x = 0 := by
  rw [calderonWavelet, SchwartzMap.integral_fourierInv_eq_apply_zero, calderonWaveletFreq_apply]
  simp [calderonProfile, Real.smoothTransition.zero_of_nonpos]

end TauCeti
