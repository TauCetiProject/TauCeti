/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.Geometry.Manifold.Measure.Differentiable
import TauCeti.Geometry.Manifold.Polish
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null

/-!
# Riemannian volume of an image under a differential bound

Differential bounds on an injective parametrization give two-sided bounds on its Riemannian
image volume by change of variables.
-/

public section

open Bundle Filter Manifold MeasureTheory Set TauCeti.Manifold
open scoped ENNReal Manifold NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- An injective parametrization in equal dimensions has a null-measurable image. The carrier
volume times each differential bound raised to the dimension gives the corresponding bound
on the image volume. -/
theorem riemannianVolume_image_bounds_of_norm_mfderiv
    (hdim : Module.finrank ℝ V = Module.finrank ℝ E) {σ : V → M} {s : Set V}
    (hs : NullMeasurableSet s volume) (hinj : InjOn σ s)
    (hσ : ∀ y ∈ s, MDifferentiableAt 𝓘(ℝ, V) I σ y)
    {c : ℝ≥0} {C : ℝ}
    (hc : ∀ y ∈ s, ∀ v : V, (c : ℝ) * ‖v‖ ≤ ‖mfderiv 𝓘(ℝ, V) I σ y v‖)
    (hC : ∀ y ∈ s, ∀ v : V, ‖mfderiv 𝓘(ℝ, V) I σ y v‖ ≤ C * ‖v‖) :
    NullMeasurableSet (σ '' s) (riemannianVolume I M) ∧
      ENNReal.ofReal ((c : ℝ) ^ Module.finrank ℝ V) * volume s ≤ riemannianVolume I M (σ '' s) ∧
      riemannianVolume I M (σ '' s) ≤ ENNReal.ofReal (C ^ Module.finrank ℝ V) * volume s := by
  obtain ⟨t, hts, ht, htae⟩ := hs.exists_measurable_subset_ae_eq
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have hnull : IsNullSet 𝓘(ℝ, V) (s \ t) :=
    (isNullSet_modelWithCornersSelf_iff volume).2 (ae_subset.1 htae.symm.subset)
  have hz : riemannianVolume I M (σ '' (s \ t)) = 0 :=
    (hnull.image_of_mdifferentiableOn hdim.le fun y hy ↦
      (hσ y hy.1).mdifferentiableWithinAt).riemannianVolume_eq_zero
  have heq : σ '' s =ᵐ[riemannianVolume I M] σ '' t := by
    refine eventuallyEqSet_iff.2 ?_
    have hst := ae_subset.2 (measure_mono_null (subset_image_sdiff σ s t) hz)
    filter_upwards [hst] with y hy
    exact ⟨hy, fun h ↦ image_mono hts h⟩
  have : T2Space H := I.isClosedEmbedding.isEmbedding.t2Space
  have hm : MeasurableSet (σ '' t) :=
    ht.image_of_continuousOn_injOn_chartedSpace V H
      (fun y hy ↦ (hσ y (hts hy)).continuousAt.continuousWithinAt) (hinj.mono hts)
  refine ⟨⟨σ '' t, hm, heq⟩, ?_⟩
  rw [← measure_congr htae, measure_congr heq]
  let b := stdOrthonormalBasis ℝ V
  have h := b.toBasis.setLIntegral_riemannianVolume_image_of_injOn hdim ht (hinj.mono hts)
    (fun y hy ↦ hσ y (hts hy)) fun _ ↦ 1
  rw [setLIntegral_one, OrthonormalBasis.addHaar_eq_volume] at h
  rw [h]
  constructor
  · rw [← setLIntegral_const]
    refine setLIntegral_mono' ht fun y hy ↦ ?_
    rw [mul_one, riemannianJacobian_eq_normDet]
    exact ENNReal.ofReal_le_ofReal
      (LinearMap.pow_finrank_le_normDet_of_mul_norm_le _ c.property (hc y (hts hy)))
  · rw [← setLIntegral_const]
    refine setLIntegral_mono' ht fun y hy ↦ ?_
    rw [mul_one, riemannianJacobian_eq_normDet]
    exact ENNReal.ofReal_le_ofReal (LinearMap.normDet_le_pow_finrank_of_norm_le _ (hC y (hts hy)))

end TauCeti
