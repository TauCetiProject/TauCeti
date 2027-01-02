/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Quasiregular.Euclidean

/-!
# Postcomposition of quasiregular maps with affine maps

A `K`-quasiregular map `f` on an open subset `Ω` of a finite-dimensional real inner product space
stays quasiregular after postcomposition with a continuous linear map `L` with outer dilatation
bound `‖L‖ⁿ ≤ K_L det L`, with constant `K * K_L`; translation by a constant does not change the
constant.

## Main results

The proof uses `HasWeakFDerivOn.clm_comp`, `ContinuousLinearMap.opNorm_comp_le` and
`LinearMap.det_comp`.
* `TauCeti.IsQuasiregularOn.add_const`: postcomposition with a translation is `K`-quasiregular.
* `TauCeti.IsQuasiregularOn.postcomp_continuousLinearMap`: postcomposition with `L` is
  `K * K_L`-quasiregular.
* `TauCeti.IsQuasiregularOn.postcomp_affine`: postcomposition with `x ↦ L (f x) + b` is
  `K * K_L`-quasiregular.
-/

public section

noncomputable section

open MeasureTheory Module Set TopologicalSpace
open scoped RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Local integrability of `‖L (Df ·)‖ⁿ` from local integrability of `‖Df ·‖ⁿ`, for a continuous
linear map `L` on the target. -/
private lemma locallyIntegrableOn_norm_pow_postcomp (L : E →L[ℝ] E) {f : E → E}
    {Df : E → E →L[ℝ] E} (hDf : HasWeakFDerivOn volume Ω f Df)
    (hLoc : LocallyIntegrableOn (fun x => ‖Df x‖ ^ finrank ℝ E) Ω volume) :
    LocallyIntegrableOn (fun x => ‖L.comp (Df x)‖ ^ finrank ℝ E) Ω volume := by
  have hLcomp : HasWeakFDerivOn volume Ω (fun x => L (f x)) (fun x => L.comp (Df x)) :=
    hDf.clm_comp L
  have hAE0 : AEStronglyMeasurable (fun x => L.comp (Df x)) (volume.restrict (Ω : Set E)) :=
    hLcomp.locallyIntegrableOn_deriv.aestronglyMeasurable
  have hAE : AEStronglyMeasurable (fun x => ‖L.comp (Df x)‖ ^ finrank ℝ E)
      (volume.restrict (Ω : Set E)) :=
    (continuous_norm.pow (finrank ℝ E)).comp_aestronglyMeasurable hAE0
  rw [locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed]
  intro k hkΩ hk
  have hIntC : IntegrableOn (fun x => ‖L‖ ^ finrank ℝ E * ‖Df x‖ ^ finrank ℝ E) k volume := by
    have h := (hLoc.integrableOn_compact_subset hkΩ hk).const_mul (‖L‖ ^ finrank ℝ E)
    simpa [IntegrableOn] using h
  have hAEk : AEStronglyMeasurable (fun x => ‖L.comp (Df x)‖ ^ finrank ℝ E)
      (volume.restrict k) :=
    hAE.mono_measure (Measure.restrict_mono hkΩ le_rfl)
  refine Integrable.mono hIntC hAEk ?_
  filter_upwards with x
  have hcomp : ‖L.comp (Df x)‖ ≤ ‖L‖ * ‖Df x‖ := ContinuousLinearMap.opNorm_comp_le L (Df x)
  have hpow : ‖L.comp (Df x)‖ ^ finrank ℝ E ≤
      (‖L‖ * ‖Df x‖) ^ finrank ℝ E := pow_le_pow_left₀ (norm_nonneg _) hcomp _
  rw [mul_pow] at hpow
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (norm_nonneg _) _),
    abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _))]
  exact hpow

/-- Postcomposition of a quasiregular map with a translation preserves quasiregularity with the
same constant. -/
theorem IsQuasiregularOn.add_const (hf : IsQuasiregularOn K Ω f) (b : E) :
    IsQuasiregularOn K Ω (fun x => f x + b) := by
  obtain ⟨Df, hDf⟩ := hf.exists_hasWeakFDerivOn
  have hDf' : HasWeakFDerivOn volume Ω (fun x => f x + b) Df := by
    have h := hDf.add (hasWeakFDerivOn_const (μ := volume) (Ω := Ω) b)
    convert h using 2
    ext x
    simp
  rw [isQuasiregularOn_iff hDf']
  refine ⟨hf.one_le, hf.continuousOn.add continuousOn_const,
    hf.locallyIntegrableOn_norm_pow hDf, ?_⟩
  filter_upwards [hf.ae_norm_pow_le_mul_det hDf] with x hx
  simpa using hx

/-- Postcomposition with a continuous linear map `L` whose outer dilatation is bounded by `K_L`
sends `K`-quasiregular maps to `K * K_L`-quasiregular maps. -/
theorem IsQuasiregularOn.postcomp_continuousLinearMap (hf : IsQuasiregularOn K Ω f)
    (L : E →L[ℝ] E) {K_L : ℝ} (hKL : 1 ≤ K_L)
    (hL : ‖L‖ ^ finrank ℝ E ≤ K_L * LinearMap.det (L : E →ₗ[ℝ] E)) :
    IsQuasiregularOn (K * K_L) Ω (fun x => L (f x)) := by
  obtain ⟨Df, hDf⟩ := hf.exists_hasWeakFDerivOn
  have hDf' : HasWeakFDerivOn volume Ω (fun x => L (f x)) (fun x => L.comp (Df x)) :=
    hDf.clm_comp L
  rw [isQuasiregularOn_iff hDf']
  refine ⟨by nlinarith [hf.one_le, hKL], L.continuous.comp_continuousOn hf.continuousOn,
    locallyIntegrableOn_norm_pow_postcomp L hDf (hf.locallyIntegrableOn_norm_pow hDf), ?_⟩
  have hLnorm : 0 ≤ ‖L‖ ^ finrank ℝ E := pow_nonneg (norm_nonneg _) _
  have hLdet_nonneg : 0 ≤ K_L * LinearMap.det (L : E →ₗ[ℝ] E) := hLnorm.trans hL
  filter_upwards [hf.ae_norm_pow_le_mul_det hDf] with x hx
  have hcomp : ‖L.comp (Df x)‖ ^ finrank ℝ E ≤
      ‖L‖ ^ finrank ℝ E * ‖Df x‖ ^ finrank ℝ E := by
    have h := ContinuousLinearMap.opNorm_comp_le L (Df x)
    calc ‖L.comp (Df x)‖ ^ finrank ℝ E ≤ (‖L‖ * ‖Df x‖) ^ finrank ℝ E :=
          pow_le_pow_left₀ (norm_nonneg _) h _
      _ = ‖L‖ ^ finrank ℝ E * ‖Df x‖ ^ finrank ℝ E := mul_pow _ _ _
  have hprod : ‖L‖ ^ finrank ℝ E * ‖Df x‖ ^ finrank ℝ E ≤
      (K_L * LinearMap.det (L : E →ₗ[ℝ] E)) *
        (K * LinearMap.det (Df x : E →ₗ[ℝ] E)) :=
    mul_le_mul hL hx (pow_nonneg (norm_nonneg _) _) hLdet_nonneg
  have hdet : LinearMap.det ((L.comp (Df x) : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      LinearMap.det (L : E →ₗ[ℝ] E) * LinearMap.det (Df x : E →ₗ[ℝ] E) :=
    LinearMap.det_comp (L : E →ₗ[ℝ] E) (Df x : E →ₗ[ℝ] E)
  rw [hdet]
  calc ‖L.comp (Df x)‖ ^ finrank ℝ E
      ≤ (K_L * LinearMap.det (L : E →ₗ[ℝ] E)) *
          (K * LinearMap.det (Df x : E →ₗ[ℝ] E)) := hcomp.trans hprod
    _ = (K * K_L) * (LinearMap.det (L : E →ₗ[ℝ] E) * LinearMap.det (Df x : E →ₗ[ℝ] E)) := by
        ring

/-- Postcomposition with an affine map `x ↦ L (f x) + b` sends `K`-quasiregular maps to
`K * K_L`-quasiregular maps whenever `‖L‖ⁿ ≤ K_L det L`. -/
theorem IsQuasiregularOn.postcomp_affine (hf : IsQuasiregularOn K Ω f) (L : E →L[ℝ] E)
    {K_L : ℝ} (hKL : 1 ≤ K_L)
    (hL : ‖L‖ ^ finrank ℝ E ≤ K_L * LinearMap.det (L : E →ₗ[ℝ] E)) (b : E) :
    IsQuasiregularOn (K * K_L) Ω (fun x => L (f x) + b) :=
  (hf.postcomp_continuousLinearMap L hKL hL).add_const b

end TauCeti

end

end
