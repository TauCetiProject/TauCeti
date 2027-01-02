/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Quasiregular.Euclidean

/-!
# Positive homotheties and positive similarities of quasiregular maps

Postcomposition with a positive scalar homothety `x ↦ c • x` (`0 < c`) preserves the outer
dilatation constant of a quasiregular map, and adding a translation does not change it either.
Together these give postcomposition with a positive similarity `x ↦ c • x + b`.

## Main results

* `TauCeti.IsQuasiregularOn.postcomp_positive_smul`: `x ↦ c • f x` is `K`-quasiregular for
  `0 < c`.
* `TauCeti.IsQuasiregularOn.postcomp_similarity`: `x ↦ c • f x + b` is `K`-quasiregular for
  `0 < c` and any translation `b`.
-/

public section

noncomputable section

open MeasureTheory Module Set TopologicalSpace
open scoped RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Postcomposition with a positive scalar homothety preserves the outer dilatation constant. -/
theorem IsQuasiregularOn.postcomp_positive_smul (hf : IsQuasiregularOn K Ω f) {c : ℝ}
    (hc : 0 < c) : IsQuasiregularOn K Ω (fun x : E => c • f x) := by
  obtain ⟨Df, hDf⟩ := hf.exists_hasWeakFDerivOn
  let L : E →L[ℝ] E := c • ContinuousLinearMap.id ℝ E
  have hDf' : HasWeakFDerivOn volume Ω (fun x : E => c • f x) (fun x : E => c • Df x) := by
    have h := hDf.clm_comp L
    have hfun : (fun x : E => L (f x)) = (fun x : E => c • f x) := by
      funext x
      simp [L]
    have hder : (fun x : E => L.comp (Df x)) = (fun x : E => c • Df x) := by
      funext x
      ext y
      simp [L]
    rw [hfun, hder] at h
    exact h
  rw [isQuasiregularOn_iff hDf']
  refine ⟨hf.one_le, (continuous_const_smul c).comp_continuousOn hf.continuousOn, ?_, ?_⟩
  · have hLocC : LocallyIntegrableOn (fun x => c ^ finrank ℝ E * ‖Df x‖ ^ finrank ℝ E)
        Ω volume :=
      (hf.locallyIntegrableOn_norm_pow hDf).smul (c ^ finrank ℝ E)
    refine LocallyIntegrableOn.congr ?_ hLocC
    filter_upwards with x
    rw [norm_smul, Real.norm_of_nonneg hc.le, mul_pow]
  · filter_upwards [hf.ae_norm_pow_le_mul_det hDf] with x hx
    have hdet : LinearMap.det ((c • Df x : E →L[ℝ] E) : E →ₗ[ℝ] E) =
        c ^ finrank ℝ E * LinearMap.det (Df x : E →ₗ[ℝ] E) := by
      rw [show ((c • Df x : E →L[ℝ] E) : E →ₗ[ℝ] E) = c • (Df x : E →ₗ[ℝ] E) from rfl]
      exact LinearMap.det_smul c (Df x : E →ₗ[ℝ] E)
    rw [hdet]
    calc ‖c • Df x‖ ^ finrank ℝ E = (c * ‖Df x‖) ^ finrank ℝ E := by
          rw [norm_smul, Real.norm_of_nonneg hc.le]
      _ = c ^ finrank ℝ E * ‖Df x‖ ^ finrank ℝ E := mul_pow _ _ _
      _ ≤ c ^ finrank ℝ E * (K * LinearMap.det (Df x : E →ₗ[ℝ] E)) :=
          mul_le_mul_of_nonneg_left hx (pow_nonneg hc.le _)
      _ = K * (c ^ finrank ℝ E * LinearMap.det (Df x : E →ₗ[ℝ] E)) := by ring

/-- Postcomposition with a translation preserves quasiregularity with the same constant. -/
private lemma isQuasiregularOn_add_const (hf : IsQuasiregularOn K Ω f) (b : E) :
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

/-- Postcomposition with a positive similarity `x ↦ c • x + b` preserves the outer dilatation
constant. -/
theorem IsQuasiregularOn.postcomp_similarity (hf : IsQuasiregularOn K Ω f) {c : ℝ}
    (hc : 0 < c) (b : E) : IsQuasiregularOn K Ω (fun x : E => c • f x + b) :=
  isQuasiregularOn_add_const (hf.postcomp_positive_smul hc) b

end TauCeti

end

end
