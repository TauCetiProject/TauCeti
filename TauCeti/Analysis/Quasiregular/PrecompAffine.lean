/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Analysis.Quasiregular.Euclidean
public import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
public import TauCeti.MeasureTheory.Function.Jacobian

/-!
# Precomposition of quasiregular maps with affine maps

A `K`-quasiregular map `f` on an open subset `Ω` of a finite-dimensional real inner product space
stays quasiregular after precomposition with an affine bijection `x ↦ A x + b` mapping `Ω'` into
`Ω`, with constant `K * K_A` whenever `‖A‖ⁿ ≤ K_A det A`.

## Main result

* `TauCeti.IsQuasiregularOn.precomp_affine`: precomposition with an affine continuous linear
  equivalence preserves quasiregularity with the expected constant.
-/

public section

noncomputable section

open MeasureTheory Module Set TopologicalSpace
open scoped RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Translation is quasi-measure-preserving for Lebesgue measure. -/
private lemma quasiMeasurePreserving_add_right (b : E) :
    QuasiMeasurePreserving (fun x : E => x + b) volume volume := by
  refine ⟨(continuous_id.add continuous_const).aemeasurable, ?_⟩
  rw [map_add_right_eq_self volume b]

/-- An affine continuous linear equivalence is quasi-measure-preserving for Lebesgue measure. -/
private lemma quasiMeasurePreserving_affine (A : E ≃L[ℝ] E) (b : E) :
    QuasiMeasurePreserving (fun x : E => A x + b) volume volume := by
  have hA : QuasiMeasurePreserving (A : E →L[ℝ] E) volume volume :=
    MeasureTheory.Measure.ContinuousLinearMap.quasiMeasurePreserving volume
      (A : E →L[ℝ] E) (by
        change LinearMap.det ((A : E →L[ℝ] E) : E →ₗ[ℝ] E) ≠ 0
        exact A.toLinearEquiv.isUnit_det'.ne_zero)
  have hb := quasiMeasurePreserving_add_right b
  have hcomp := hb.comp hA
  simpa [Function.comp_def] using hcomp

/-- Local integrability of `‖(Df (A · + b)) ∘ A‖ⁿ` from local integrability of
`‖Df (A · + b)‖ⁿ`. -/
private lemma locallyIntegrableOn_norm_pow_precomp (A : E →L[ℝ] E) {f : E → E}
    {Df : E → E →L[ℝ] E} {b : E} {Ω' : Opens E}
    (hDf' : HasWeakFDerivOn volume Ω' (fun x => f (A x + b))
      (fun x => (Df (A x + b)).comp A))
    (hLoc : LocallyIntegrableOn (fun x => ‖Df (A x + b)‖ ^ finrank ℝ E) Ω' volume) :
    LocallyIntegrableOn (fun x => ‖(Df (A x + b)).comp A‖ ^ finrank ℝ E) Ω' volume := by
  have hAE0 : AEStronglyMeasurable (fun x => (Df (A x + b)).comp A)
      (volume.restrict (Ω' : Set E)) :=
    hDf'.locallyIntegrableOn_deriv.aestronglyMeasurable
  have hAE' : AEStronglyMeasurable (fun x => ‖(Df (A x + b)).comp A‖ ^ finrank ℝ E)
      (volume.restrict (Ω' : Set E)) := by
    exact (continuous_norm.pow (finrank ℝ E)).comp_aestronglyMeasurable hAE0
  rw [locallyIntegrableOn_iff Ω'.isOpen.isLocallyClosed]
  intro k hkΩ hk
  have hIntC : IntegrableOn (fun x => ‖A‖ ^ finrank ℝ E * ‖Df (A x + b)‖ ^ finrank ℝ E)
      k volume := by
    have h := (hLoc.integrableOn_compact_subset hkΩ hk).const_mul (‖A‖ ^ finrank ℝ E)
    simpa [IntegrableOn] using h
  have hAEk : AEStronglyMeasurable (fun x => ‖(Df (A x + b)).comp A‖ ^ finrank ℝ E)
      (volume.restrict k) :=
    hAE'.mono_measure (Measure.restrict_mono hkΩ le_rfl)
  refine Integrable.mono hIntC hAEk ?_
  filter_upwards with x
  have hcomp : ‖(Df (A x + b)).comp A‖ ≤ ‖Df (A x + b)‖ * ‖A‖ :=
    ContinuousLinearMap.opNorm_comp_le (Df (A x + b)) A
  have hpow : ‖(Df (A x + b)).comp A‖ ^ finrank ℝ E ≤
      (‖Df (A x + b)‖ * ‖A‖) ^ finrank ℝ E := pow_le_pow_left₀ (norm_nonneg _) hcomp _
  rw [mul_pow] at hpow
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (norm_nonneg _) _),
    abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _))]
  simpa [mul_comm] using hpow

/-- The a.e. outer-dilatation inequality for the precomposition with an affine bijection. -/
private lemma ae_norm_pow_le_mul_det_precomp {K : ℝ} {Ω Ω' : Opens E} {f : E → E}
    {Df : E → E →L[ℝ] E} (hf : IsQuasiregularOn K Ω f)
    (hDf : HasWeakFDerivOn volume Ω f Df) (A : E ≃L[ℝ] E) (b : E) {K_A : ℝ}
    (hA : ‖(A : E →L[ℝ] E)‖ ^ finrank ℝ E ≤ K_A * LinearMap.det (A : E →ₗ[ℝ] E))
    (hmaps : MapsTo (fun x : E => A x + b) (Ω' : Set E) (Ω : Set E)) :
    ∀ᵐ x ∂volume.restrict (Ω' : Set E),
      ‖(Df (A x + b)).comp (A : E →L[ℝ] E)‖ ^ finrank ℝ E ≤
        (K * K_A) * LinearMap.det
          (((Df (A x + b)).comp (A : E →L[ℝ] E) : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
  have hqmp := quasiMeasurePreserving_affine A b
  have hDf_global : ∀ᵐ y ∂volume, y ∈ (Ω : Set E) →
      ‖Df y‖ ^ finrank ℝ E ≤ K * LinearMap.det (Df y : E →ₗ[ℝ] E) :=
    (ae_restrict_iff' Ω.isOpen.measurableSet).mp (hf.ae_norm_pow_le_mul_det hDf)
  have hpre := hqmp.ae hDf_global
  refine (ae_restrict_iff' Ω'.isOpen.measurableSet).mpr ?_
  filter_upwards [hpre] with x hx hxmem
  have hx' := hx (hmaps hxmem)
  have hA_nonneg : 0 ≤ ‖(A : E →L[ℝ] E)‖ ^ finrank ℝ E := pow_nonneg (norm_nonneg _) _
  have hcomp : ‖(Df (A x + b)).comp (A : E →L[ℝ] E)‖ ^ finrank ℝ E ≤
      ‖(A : E →L[ℝ] E)‖ ^ finrank ℝ E * ‖Df (A x + b)‖ ^ finrank ℝ E := by
    have h := ContinuousLinearMap.opNorm_comp_le (Df (A x + b)) (A : E →L[ℝ] E)
    calc ‖(Df (A x + b)).comp (A : E →L[ℝ] E)‖ ^ finrank ℝ E
        ≤ (‖Df (A x + b)‖ * ‖(A : E →L[ℝ] E)‖) ^ finrank ℝ E :=
          pow_le_pow_left₀ (norm_nonneg _) h _
      _ = ‖Df (A x + b)‖ ^ finrank ℝ E * ‖(A : E →L[ℝ] E)‖ ^ finrank ℝ E :=
          mul_pow _ _ _
      _ = ‖(A : E →L[ℝ] E)‖ ^ finrank ℝ E * ‖Df (A x + b)‖ ^ finrank ℝ E := by
        rw [mul_comm]
  have hprod : ‖(A : E →L[ℝ] E)‖ ^ finrank ℝ E * ‖Df (A x + b)‖ ^ finrank ℝ E ≤
      (K_A * LinearMap.det (A : E →ₗ[ℝ] E)) *
        (K * LinearMap.det (Df (A x + b) : E →ₗ[ℝ] E)) :=
    mul_le_mul hA hx' (pow_nonneg (norm_nonneg _) _) (hA_nonneg.trans hA)
  have hdet' : LinearMap.det
      (((Df (A x + b)).comp (A : E →L[ℝ] E) : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      LinearMap.det (Df (A x + b) : E →ₗ[ℝ] E) * LinearMap.det (A : E →ₗ[ℝ] E) :=
    LinearMap.det_comp (Df (A x + b) : E →ₗ[ℝ] E) (A : E →ₗ[ℝ] E)
  rw [hdet']
  calc ‖(Df (A x + b)).comp (A : E →L[ℝ] E)‖ ^ finrank ℝ E
      ≤ (K_A * LinearMap.det (A : E →ₗ[ℝ] E)) *
          (K * LinearMap.det (Df (A x + b) : E →ₗ[ℝ] E)) := hcomp.trans hprod
    _ = (K * K_A) * (LinearMap.det (Df (A x + b) : E →ₗ[ℝ] E) *
          LinearMap.det (A : E →ₗ[ℝ] E)) := by ring

/-- **Precomposition with an affine bijection**: if `f` is `K`-quasiregular on `Ω` and
`x ↦ A x + b` maps `Ω'` into `Ω` with `‖A‖ⁿ ≤ K_A det A`, then `x ↦ f (A x + b)` is
`K * K_A`-quasiregular on `Ω'`. -/
theorem IsQuasiregularOn.precomp_affine {Ω Ω' : Opens E} (hf : IsQuasiregularOn K Ω f)
    (A : E ≃L[ℝ] E) (b : E) {K_A : ℝ} (hKA : 1 ≤ K_A)
    (hA : ‖(A : E →L[ℝ] E)‖ ^ finrank ℝ E ≤ K_A * LinearMap.det (A : E →ₗ[ℝ] E))
    (hmaps : MapsTo (fun x : E => A x + b) (Ω' : Set E) (Ω : Set E)) :
    IsQuasiregularOn (K * K_A) Ω' (fun x : E => f (A x + b)) := by
  obtain ⟨Df, hDf⟩ := hf.exists_hasWeakFDerivOn
  have hDf' : HasWeakFDerivOn volume Ω' (fun x => f (A x + b))
      (fun x => (Df (A x + b)).comp (A : E →L[ℝ] E)) :=
    hDf.comp_continuousLinearEquiv_add A b hmaps
  have hcont : ContinuousOn (fun x => f (A x + b)) Ω' :=
    hf.continuousOn.comp (A.continuous.add continuous_const).continuousOn hmaps
  have hΦ : ContDiffOn ℝ 1 (fun x : E => A x + b) (Ω' : Set E) :=
    (A.contDiff.add contDiff_const).contDiffOn
  have hdet : ∀ x ∈ (Ω' : Set E), (fderiv ℝ (fun x : E => A x + b) x).det ≠ 0 := by
    intro x _hx
    rw [fderiv_add_const, A.fderiv]
    exact A.toLinearEquiv.isUnit_det'.ne_zero
  have hLocPre : LocallyIntegrableOn (fun x => ‖Df (A x + b)‖ ^ finrank ℝ E) Ω' volume :=
    (hf.locallyIntegrableOn_norm_pow hDf).comp_contDiffOn_diffeo Ω'.isOpen hΦ hdet hmaps
  have hloc : LocallyIntegrableOn
      (fun x => ‖(Df (A x + b)).comp (A : E →L[ℝ] E)‖ ^ finrank ℝ E) Ω' volume :=
    locallyIntegrableOn_norm_pow_precomp (A : E →L[ℝ] E) (Ω' := Ω') hDf' hLocPre
  rw [isQuasiregularOn_iff hDf']
  exact ⟨by nlinarith [hf.one_le, hKA], hcont, hloc,
    ae_norm_pow_le_mul_det_precomp hf hDf A b hA hmaps⟩

end TauCeti

end

end
