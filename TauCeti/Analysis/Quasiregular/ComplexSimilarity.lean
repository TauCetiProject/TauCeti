/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.Analysis.Quasiregular.Euclidean

/-!
# Complex similarities of quasiregular maps

A complex similarity `z ↦ a * z + b` (`a : ℂ`) is an orientation-preserving similarity of the
plane; postcomposition with it preserves the outer dilatation constant of a quasiregular map.
The case `a = 0` is the constant map and is included.

## Main results

* `TauCeti.IsQuasiregularOn.postcomp_complex_mul`: `z ↦ a * f z`.
* `TauCeti.IsQuasiregularOn.postcomp_complex_similarity`: `z ↦ a * f z + b`.
-/

public section

noncomputable section

open MeasureTheory Module Set TopologicalSpace
open scoped RealInnerProductSpace

namespace TauCeti

/-- Complex multiplication `z ↦ a * z` as a real-linear continuous map on `ℂ`. -/
private noncomputable def complexMulCLM (a : ℂ) : ℂ →L[ℝ] ℂ :=
  a • (1 : ℂ →L[ℝ] ℂ)

private lemma complexMulCLM_apply (a z : ℂ) : complexMulCLM a z = a * z := by
  simp [complexMulCLM]

private lemma norm_complexMulCLM (a : ℂ) : ‖complexMulCLM a‖ = ‖a‖ := by
  calc ‖complexMulCLM a‖ = ‖a‖ * ‖(1 : ℂ →L[ℝ] ℂ)‖ := norm_smul a _
    _ = ‖a‖ := by simp

private lemma det_complexMulCLM (a : ℂ) :
    LinearMap.det (complexMulCLM a : ℂ →ₗ[ℝ] ℂ) = ‖a‖ ^ 2 := by
  have hmat : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
      (complexMulCLM a : ℂ →ₗ[ℝ] ℂ) = !![a.re, -a.im; a.im, a.re] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, complexMulCLM, Complex.basisOneI, Complex.mul_re,
        Complex.mul_im]
  rw [← LinearMap.det_toMatrix Complex.basisOneI, hmat, Matrix.det_fin_two_of]
  rw [← sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

variable {K : ℝ} {Ω : Opens ℂ} {f : ℂ → ℂ}

/-- Local integrability of `‖L.comp (Df ·)‖ⁿ` from local integrability of `‖Df ·‖ⁿ`, for a
continuous linear map `L : ℂ →L[ℝ] ℂ`. -/
private lemma locallyIntegrableOn_norm_pow_comp (L : ℂ →L[ℝ] ℂ)
    {Df : ℂ → ℂ →L[ℝ] ℂ} (hDf : HasWeakFDerivOn volume Ω f Df)
    (hLoc : LocallyIntegrableOn (fun z => ‖Df z‖ ^ finrank ℝ ℂ) Ω volume) :
    LocallyIntegrableOn (fun z => ‖L.comp (Df z)‖ ^ finrank ℝ ℂ) Ω volume := by
  have hLcomp : HasWeakFDerivOn volume Ω (fun z => L (f z)) (fun z => L.comp (Df z)) :=
    hDf.clm_comp L
  have hAE0 : AEStronglyMeasurable (fun z => L.comp (Df z)) (volume.restrict (Ω : Set ℂ)) :=
    hLcomp.locallyIntegrableOn_deriv.aestronglyMeasurable
  rw [locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed]
  intro k hkΩ hk
  have hIntC : IntegrableOn (fun z => ‖L‖ ^ finrank ℝ ℂ * ‖Df z‖ ^ finrank ℝ ℂ) k volume := by
    have h := (hLoc.integrableOn_compact_subset hkΩ hk).const_mul (‖L‖ ^ finrank ℝ ℂ)
    simpa [IntegrableOn] using h
  have hAEk : AEStronglyMeasurable (fun z => ‖L.comp (Df z)‖ ^ finrank ℝ ℂ)
      (volume.restrict k) :=
    (continuous_norm.pow (finrank ℝ ℂ)).comp_aestronglyMeasurable
      (hAE0.mono_measure (Measure.restrict_mono hkΩ le_rfl))
  refine Integrable.mono hIntC hAEk ?_
  filter_upwards with z
  have hcomp : ‖L.comp (Df z)‖ ≤ ‖L‖ * ‖Df z‖ := ContinuousLinearMap.opNorm_comp_le L (Df z)
  have hpow : ‖L.comp (Df z)‖ ^ finrank ℝ ℂ ≤ (‖L‖ * ‖Df z‖) ^ finrank ℝ ℂ :=
    pow_le_pow_left₀ (norm_nonneg _) hcomp _
  rw [mul_pow] at hpow
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (norm_nonneg _) _),
    abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _))]
  exact hpow

/-- Postcomposition with complex multiplication `z ↦ a * z` preserves the outer dilatation
constant. -/
theorem IsQuasiregularOn.postcomp_complex_mul (hf : IsQuasiregularOn K Ω f) (a : ℂ) :
    IsQuasiregularOn K Ω (fun z : ℂ => a * f z) := by
  obtain ⟨Df, hDf⟩ := hf.exists_hasWeakFDerivOn
  let L : ℂ →L[ℝ] ℂ := complexMulCLM a
  have hDf' : HasWeakFDerivOn volume Ω (fun z : ℂ => a * f z) (fun z => L.comp (Df z)) := by
    have h := hDf.clm_comp L
    have hfun : (fun z : ℂ => L (f z)) = (fun z : ℂ => a * f z) := by
      funext z
      exact complexMulCLM_apply a (f z)
    rw [hfun] at h
    exact h
  rw [isQuasiregularOn_iff hDf']
  refine ⟨hf.one_le, L.continuous.comp_continuousOn hf.continuousOn, ?_, ?_⟩
  · exact locallyIntegrableOn_norm_pow_comp L hDf (hf.locallyIntegrableOn_norm_pow hDf)
  · filter_upwards [hf.ae_norm_pow_le_mul_det hDf] with z hz
    have hLnorm : ‖L‖ = ‖a‖ := norm_complexMulCLM a
    have hLdet : LinearMap.det (L : ℂ →ₗ[ℝ] ℂ) = ‖a‖ ^ 2 := det_complexMulCLM a
    have hcomp : ‖L.comp (Df z)‖ ^ finrank ℝ ℂ ≤
        ‖L‖ ^ finrank ℝ ℂ * ‖Df z‖ ^ finrank ℝ ℂ := by
      have h := ContinuousLinearMap.opNorm_comp_le L (Df z)
      calc ‖L.comp (Df z)‖ ^ finrank ℝ ℂ ≤ (‖L‖ * ‖Df z‖) ^ finrank ℝ ℂ :=
            pow_le_pow_left₀ (norm_nonneg _) h _
        _ = ‖L‖ ^ finrank ℝ ℂ * ‖Df z‖ ^ finrank ℝ ℂ := mul_pow _ _ _
    have hprod : ‖L‖ ^ finrank ℝ ℂ * ‖Df z‖ ^ finrank ℝ ℂ ≤
        ‖L‖ ^ finrank ℝ ℂ * (K * LinearMap.det (Df z : ℂ →ₗ[ℝ] ℂ)) :=
      mul_le_mul_of_nonneg_left hz (pow_nonneg (norm_nonneg _) _)
    have hdet : LinearMap.det ((L.comp (Df z) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
        LinearMap.det (L : ℂ →ₗ[ℝ] ℂ) * LinearMap.det (Df z : ℂ →ₗ[ℝ] ℂ) :=
      LinearMap.det_comp (L : ℂ →ₗ[ℝ] ℂ) (Df z : ℂ →ₗ[ℝ] ℂ)
    rw [hdet, hLdet]
    rw [hLnorm] at hcomp hprod
    have hfin : finrank ℝ ℂ = 2 := Complex.finrank_real_complex
    rw [hfin] at hcomp hprod ⊢
    calc ‖L.comp (Df z)‖ ^ 2
        ≤ ‖a‖ ^ 2 * ‖Df z‖ ^ 2 := hcomp
      _ ≤ ‖a‖ ^ 2 * (K * LinearMap.det (Df z : ℂ →ₗ[ℝ] ℂ)) := hprod
      _ = K * (‖a‖ ^ 2 * LinearMap.det (Df z : ℂ →ₗ[ℝ] ℂ)) := by ring

/-- Postcomposition with an affine complex similarity `z ↦ a * z + b` preserves the outer
dilatation constant. -/
theorem IsQuasiregularOn.postcomp_complex_similarity (hf : IsQuasiregularOn K Ω f) (a b : ℂ) :
    IsQuasiregularOn K Ω (fun z : ℂ => a * f z + b) := by
  have hf' := hf.postcomp_complex_mul a
  obtain ⟨Df', hDf'⟩ := hf'.exists_hasWeakFDerivOn
  have hDf'' : HasWeakFDerivOn volume Ω (fun z : ℂ => a * f z + b) Df' := by
    have h := hDf'.add (hasWeakFDerivOn_const (μ := volume) (Ω := Ω) b)
    convert h using 2
    ext z
    simp
  rw [isQuasiregularOn_iff hDf'']
  refine ⟨hf'.one_le, hf'.continuousOn.add continuousOn_const,
    hf'.locallyIntegrableOn_norm_pow hDf', ?_⟩
  filter_upwards [hf'.ae_norm_pow_le_mul_det hDf'] with z hz
  simpa using hz

end TauCeti

end

end
