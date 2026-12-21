/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Normed.Group.RadialFunction
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Calculus.BumpFunction.Radial
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.SpecialFunctions.SmoothTransition.Radial

/-!
# Radial bumps and Littlewood–Paley wavelets for the `T(1)` theorem

On a finite-dimensional real inner product space `V`, we construct the two Schwartz functions
used in the paraproduct and Littlewood–Paley decompositions for the `T(1)` theorem:

* `TauCeti.normalizedRadialBump`: a real-valued, radial, compactly supported bump
  `φ ∈ 𝓢(V, ℂ)` with `∫ φ = 1` and `tsupport φ ⊆ closedBall 0 (1 / 2)`.
* `TauCeti.dyadicWavelet`: a real-valued, radial Schwartz function `ψ ∈ 𝓢(V, ℂ)` whose Fourier
  transform `𝓕 ψ` is supported in the annulus `{ξ | 1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2}` and satisfies
  `∫ t in Ioi 0, (𝓕 ψ (t • ξ)) ^ 2 / t = 1` for every `ξ ≠ 0`; in particular `∫ ψ = 0`.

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

/-- A real-valued, radial, compactly supported smooth bump `φ ∈ 𝓢(V, ℂ)` with `∫ φ = 1` and
`tsupport φ ⊆ closedBall 0 (1 / 2)`. -/
noncomputable def normalizedRadialBump : 𝓢(V, ℂ) :=
  let h := Measure.exists_contDiff_radial_mollifier (volume : Measure V)
    (by norm_num : (0 : ℝ) < 1 / 2)
  (h.choose_spec.2.2.2.2.2.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp h.choose_spec.1)

variable {V}

/-- `normalizedRadialBump V` is radial. -/
theorem isRadial_normalizedRadialBump : (normalizedRadialBump V : V → ℂ).IsRadial := fun _ _ hxy ↦
  congrArg Complex.ofReal <|
    (Measure.exists_contDiff_radial_mollifier (volume : Measure V)
      (by norm_num : (0 : ℝ) < 1 / 2)).choose_spec.2.1 hxy

/-- `normalizedRadialBump V` is even. -/
@[simp]
theorem normalizedRadialBump_neg (x : V) :
    normalizedRadialBump V (-x) = normalizedRadialBump V x :=
  isRadial_normalizedRadialBump.even x

/-- `normalizedRadialBump V` is real-valued. -/
@[simp]
theorem im_normalizedRadialBump (x : V) : (normalizedRadialBump V x).im = 0 := by
  simp [normalizedRadialBump]

/-- `normalizedRadialBump V` has topological support contained in `closedBall 0 (1 / 2)`. -/
theorem tsupport_normalizedRadialBump_subset_closedBall :
    tsupport (normalizedRadialBump V) ⊆ closedBall (0 : V) (1 / 2) := by
  have hsupp := (Measure.exists_contDiff_radial_mollifier (volume : Measure V)
    (by norm_num : (0 : ℝ) < 1 / 2)).choose_spec.2.2.2.2.1
  refine (tsupport_comp_subset Complex.ofReal_zero _).trans ?_
  rw [tsupport, hsupp, closure_ball (0 : V) (by norm_num)]

/-- `normalizedRadialBump V` has compact support. -/
theorem hasCompactSupport_normalizedRadialBump : HasCompactSupport (normalizedRadialBump V) :=
  (Measure.exists_contDiff_radial_mollifier (volume : Measure V)
    (by norm_num : (0 : ℝ) < 1 / 2)).choose_spec.2.2.2.2.2.comp_left Complex.ofReal_zero

/-- `normalizedRadialBump V` has integral `1`. -/
theorem integral_normalizedRadialBump : ∫ x : V, normalizedRadialBump V x = 1 := by
  have hspec := (Measure.exists_contDiff_radial_mollifier (volume : Measure V)
    (by norm_num : (0 : ℝ) < 1 / 2)).choose_spec
  -- Unfold `normalizedRadialBump` to `Complex.ofReal` composed with the real radial mollifier.
  change ∫ x : V, ((((Measure.exists_contDiff_radial_mollifier (volume : Measure V)
    (by norm_num : (0 : ℝ) < 1 / 2)).choose x) : ℝ) : ℂ) = 1
  rw [integral_complex_ofReal, hspec.2.2.2.1, Complex.ofReal_one]

/-- The normalized radial frequency cutoff supported in `{ξ | 1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2}`. -/
private noncomputable def dyadicWaveletFreq (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] : 𝓢(V, ℂ) :=
  let c : ℝ := ∫ s in Ioi (0 : ℝ),
    (Real.smoothTransition (-1 + 4 * s ^ 2) * Real.smoothTransition (4 + (-1) * s ^ 2)) ^ 2 / s
  let u : V → ℝ := fun ξ ↦
    Real.smoothTransition (-1 + 4 * ‖ξ - 0‖ ^ 2) *
      Real.smoothTransition (4 + (-1) * ‖ξ - 0‖ ^ 2)
  have hu_cd : ContDiff ℝ ∞ u :=
    (Real.smoothTransition.contDiff_add_mul_norm_sub_sq 0 (-1) 4).mul
      (Real.smoothTransition.contDiff_add_mul_norm_sub_sq 0 4 (-1))
  have hu_tsupp : tsupport u ⊆ closedBall (0 : V) 2 := by
    refine tsupport_mul_subset_right.trans
      ((Real.smoothTransition.tsupport_add_mul_norm_sub_sq_subset 0 4 (-1)).trans fun ξ hξ ↦ ?_)
    simp only [mem_ofPred_eq, sub_zero, neg_mul, one_mul] at hξ
    rw [mem_closedBall_zero_iff]
    nlinarith [norm_nonneg ξ]
  have hu_comp : HasCompactSupport u :=
    (isCompact_closedBall (0 : V) 2).of_isClosed_subset (isClosed_tsupport _) hu_tsupp
  have hcomp : HasCompactSupport (fun ξ ↦ (Real.sqrt c)⁻¹ * u ξ) := hu_comp.mul_left
  (hcomp.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hu_cd))

variable (V) in
/-- A real-valued, radial Schwartz wavelet `ψ ∈ 𝓢(V, ℂ)` whose Fourier transform is supported in
`{ξ | 1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2}` and satisfies `∫_0^∞ (𝓕 ψ (t • ξ)) ^ 2 dt / t = 1` for `ξ ≠ 0`. -/
noncomputable def dyadicWavelet : 𝓢(V, ℂ) :=
  𝓕⁻ (dyadicWaveletFreq V)

/-- `dyadicWavelet V` is radial. -/
theorem isRadial_dyadicWavelet : (dyadicWavelet V : V → ℂ).IsRadial := by
  intro x y hxy
  -- Reflect across the hyperplane orthogonal to `x - y` so that `ρ x = y`.
  let ρ : V ≃ₗᵢ[ℝ] V := Submodule.reflection (ℝ ∙ (x - y))ᗮ
  have hcomp : (dyadicWaveletFreq V : V → ℂ) ∘ ρ.toContinuousLinearEquiv = dyadicWaveletFreq V := by
    ext ξ
    simp [dyadicWaveletFreq, ρ.norm_map]
  have hdet : |LinearMap.det ρ.toContinuousLinearEquiv.toLinearEquiv.toLinearMap| = 1 := by
    -- Underlying `LinearMap` of `ρ.toContinuousLinearEquiv` is `ρ.toLinearMap`.
    change |LinearMap.det ρ.toLinearMap| = 1
    rw [Submodule.det_reflection, abs_neg_one_pow]
  have hadj : ContinuousLinearMap.adjoint (ρ.toContinuousLinearEquiv.symm : V →L[ℝ] V) x = y := by
    refine ext_inner_right ℝ fun z ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    -- Coercion of `ρ.toContinuousLinearEquiv.symm` agrees with `ρ.symm`.
    change ⟪x, ρ.symm z⟫ = ⟪y, z⟫
    rw [← ρ.inner_map_map x (ρ.symm z), ρ.apply_symm_apply, Submodule.reflection_sub hxy]
  have hfourier := ρ.toContinuousLinearEquiv.fourierInv_comp (dyadicWaveletFreq V : V → ℂ) x
  rw [hcomp, hdet, inv_one, one_smul, hadj] at hfourier
  simpa only [dyadicWavelet, SchwartzMap.fourierInv_coe] using hfourier

/-- `dyadicWavelet V` is even. -/
@[simp]
theorem dyadicWavelet_neg (x : V) : dyadicWavelet V (-x) = dyadicWavelet V x :=
  isRadial_dyadicWavelet.even x

/-- `dyadicWavelet V` is real-valued. -/
@[simp]
theorem im_dyadicWavelet (x : V) : (dyadicWavelet V x).im = 0 := by
  rw [← Complex.conj_eq_iff_im, ← Complex.star_def, dyadicWavelet, SchwartzMap.fourierInv_coe,
    Real.star_fourierInv_apply]
  refine congrFun (congrArg 𝓕⁻ (funext fun ξ ↦ ?_)) x
  simp [dyadicWaveletFreq]

/-- `𝓕 (dyadicWavelet V)` has topological support in the annulus `{ξ | 1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2}`. -/
theorem tsupport_fourier_dyadicWavelet_subset :
    tsupport (𝓕 (dyadicWavelet V) : 𝓢(V, ℂ)) ⊆ {ξ : V | 1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2} := by
  rw [dyadicWavelet, FourierInvPair.fourier_fourierInv_eq]
  refine (tsupport_comp_subset Complex.ofReal_zero _).trans
    (tsupport_mul_subset_right.trans fun ξ hξ ↦ ?_)
  have h1 := Real.smoothTransition.tsupport_add_mul_norm_sub_sq_subset (0 : V) (-1) 4
    (tsupport_mul_subset_left hξ)
  have h2 := Real.smoothTransition.tsupport_add_mul_norm_sub_sq_subset (0 : V) 4 (-1)
    (tsupport_mul_subset_right hξ)
  simp only [mem_ofPred_eq, sub_zero, neg_mul, one_mul] at h1 h2
  exact ⟨by nlinarith [norm_nonneg ξ], by nlinarith [norm_nonneg ξ]⟩

/-- `dyadicWavelet V` satisfies the Calderón reproducing normalization
`∫ t in Ioi 0, (𝓕 (dyadicWavelet V) (t • ξ)) ^ 2 / t = 1` for every `ξ ≠ 0`. -/
theorem integral_fourier_dyadicWavelet_sq_div {ξ : V} (hξ : ξ ≠ 0) :
    ∫ t in Ioi (0 : ℝ), (𝓕 (dyadicWavelet V) (t • ξ)) ^ 2 / (t : ℂ) = 1 := by
  rw [dyadicWavelet, FourierInvPair.fourier_fourierInv_eq]
  let h : ℝ → ℝ := fun s ↦
    Real.smoothTransition (-1 + 4 * s ^ 2) * Real.smoothTransition (4 + (-1) * s ^ 2)
  set c : ℝ := ∫ s in Ioi (0 : ℝ), (h s) ^ 2 / s
  -- First show the 1D normalization constant `c` is strictly positive.
  have hc_pos : 0 < c := by
    have hint_Icc : IntegrableOn (fun s : ℝ ↦ (h s) ^ 2 / s) (Icc (1 / 2) 2) :=
      ((((Real.smoothTransition.continuous.comp (by fun_prop)).mul
        (Real.smoothTransition.continuous.comp (by fun_prop))).pow 2).continuousOn.div
        continuousOn_id fun s hs ↦ by simp only [id_eq]; linarith [hs.1]).integrableOn_Icc
    -- The integrand vanishes on `Ioi 0 \ Icc (1 / 2) 2`, so it is integrable on `Ioi 0`.
    have hint : IntegrableOn (fun s : ℝ ↦ (h s) ^ 2 / s) (Ioi 0) := by
      rw [show Ioi (0 : ℝ) = Icc (1 / 2) 2 ∪ (Ioi 0 \ Icc (1 / 2) 2) from
        (union_sdiff_cancel fun s hs ↦ mem_Ioi.mpr (by linarith [hs.1])).symm]
      refine hint_Icc.union (integrableOn_zero.congr_fun (fun s ⟨hs0, hs⟩ ↦ ?_)
        (measurableSet_Ioi.diff measurableSet_Icc))
      rcases not_and_or.mp hs with hlt | hgt
      · simp [h, Real.smoothTransition.zero_of_nonpos (by nlinarith [mem_Ioi.mp hs0] :
          -1 + 4 * s ^ 2 ≤ 0)]
      · simp [h, Real.smoothTransition.zero_of_nonpos (by nlinarith : 4 + -s ^ 2 ≤ 0)]
    -- On `[1, 3 / 2]`, `h s = 1`, so `(h s) ^ 2 / s ≥ 2 / 3` and `c ≥ 1 / 3 > 0`.
    have hsub : Icc (1 : ℝ) (3 / 2) ⊆ Ioi 0 := fun s hs ↦ mem_Ioi.mpr (by linarith [hs.1])
    have hge : ∫ s in Icc (1 : ℝ) (3 / 2), (2 / 3 : ℝ) ≤ c := by
      refine (setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
        (hint.mono_set hsub) measurableSet_Icc fun s hs ↦ ?_).trans
        (setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
          div_nonneg (sq_nonneg _) (le_of_lt hs)) (Filter.Eventually.of_forall hsub))
      have h1 := Real.smoothTransition.one_of_one_le (by nlinarith [hs.1] : 1 ≤ -1 + 4 * s ^ 2)
      have h2 := Real.smoothTransition.one_of_one_le (by nlinarith [hs.1, hs.2] :
        1 ≤ 4 + -s ^ 2)
      have hval : (h s) ^ 2 / s = s⁻¹ := by simp [h, h1, h2]
      have h23 : (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ := by norm_num
      rw [hval, h23]
      exact inv_anti₀ (by linarith [hs.1]) hs.2
    simp only [setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc_of_le (by norm_num : (1 : ℝ) ≤ 3 / 2)] at hge
    linarith
  -- Change variables `s = t * ‖ξ‖` on `Ioi 0` to cancel `‖ξ‖` and `c`.
  have hnorm : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have heq : ∀ t ∈ Ioi (0 : ℝ), (dyadicWaveletFreq V (t • ξ)) ^ 2 / (t : ℂ) =
      (((Real.sqrt c)⁻¹ ^ 2 * (‖ξ‖ * ((h (t * ‖ξ‖)) ^ 2 / (t * ‖ξ‖))) : ℝ) : ℂ) := fun t ht ↦ by
    -- Unfold `dyadicWaveletFreq` at `t • ξ` to the radial profile `h ‖t • ξ - 0‖`.
    change (((Real.sqrt c)⁻¹ * h ‖t • ξ - 0‖ : ℝ) : ℂ) ^ 2 / (t : ℂ) = _
    rw [sub_zero, norm_smul, Real.norm_of_nonneg (le_of_lt ht)]
    push_cast; field_simp [hnorm.ne', ne_of_gt ht]
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_complex_ofReal, integral_const_mul,
    integral_const_mul, integral_comp_mul_right_Ioi (fun s ↦ (h s) ^ 2 / s) 0 hnorm,
    zero_mul, smul_eq_mul, inv_pow, Real.sq_sqrt hc_pos.le]
  have hprod : c⁻¹ * (‖ξ‖ * (‖ξ‖⁻¹ * c)) = 1 := by field_simp [hnorm.ne', hc_pos.ne']
  rw [hprod, Complex.ofReal_one]

/-- `dyadicWavelet V` has integral `0`. -/
theorem integral_dyadicWavelet : ∫ x : V, dyadicWavelet V x = 0 := by
  have h0 : 𝓕 (dyadicWavelet V : V → ℂ) 0 = ∫ x : V, dyadicWavelet V x := by
    simp [Real.fourier_eq]
  rw [← h0, ← SchwartzMap.fourier_coe, dyadicWavelet, FourierInvPair.fourier_fourierInv_eq]
  simp [dyadicWaveletFreq, Real.smoothTransition.zero_of_nonpos]

end TauCeti
