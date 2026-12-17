/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Giada Franz, The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import TauCeti.Analysis.InnerProductSpace.NormDet.Basic
import TauCeti.Geometry.Manifold.Measure.Differentiable
import TauCeti.Geometry.Manifold.Polish
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null

/-!
# Riemannian volume of an image under a differential bound

Differential bounds on an injective parametrization give two-sided bounds on its Riemannian
image volume by change of variables.

## Main results

* `TauCeti.image_ae_eq_image_of_subset_of_mdifferentiableAt`: removing a null subset from a
  carrier of pointwise differentiability changes its image only by a Riemannian null set.
* `TauCeti.nullMeasurableSet_image_of_injOn_mdifferentiableAt`: an injective map differentiable
  at every point of a null-measurable carrier has a null-measurable image when the target
  dimension is at least the source dimension.
* `Module.Basis.setLIntegral_riemannianVolume_image_of_injOn₀`: change of variables on a
  null-measurable injective carrier for arbitrary bases and nonnegative weights.
* `TauCeti.riemannianVolume_image_eq_setLIntegral_riemannianJacobian_of_injOn`: the image volume
  of a null-measurable injective carrier equals its Jacobian integral.
* `TauCeti.le_riemannianVolume_image_of_le_norm_mfderiv`: a lower differential bound gives a
  lower image-volume bound.
* `TauCeti.riemannianVolume_image_le_of_norm_mfderiv_le`: an upper differential bound gives an
  upper image-volume bound.

## References

The upper bound is adapted from Giada Franz's image-volume comparison in
[ColdingMinicozziTheory][source], generalized here to null-measurable carriers and complemented
by a lower bound.

[source]: https://github.com/riccardobrasca/ColdingMinicozziTheory/blob/88d8ecdaceec36c8f20627e716bd108dfcd80d80/ForTauCeti/Geometry/Manifold/Riemannian/Immersion/EpsilonRegularity/CurvedScaleGraph.lean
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
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- A map differentiable at every point of `s` sends an almost-everywhere equal subset `t`
to an almost-everywhere equal image, provided the target dimension is at least the source
dimension. No injectivity or measurability of either carrier is required. -/
theorem image_ae_eq_image_of_subset_of_mdifferentiableAt
    (hdim : Module.finrank ℝ F ≤ Module.finrank ℝ E) {σ : F → M} {s t : Set F}
    {μ : Measure F} [μ.IsAddHaarMeasure] (hts : t ⊆ s) (htae : t =ᵐ[μ] s)
    (hσ : ∀ y ∈ s, MDifferentiableAt 𝓘(ℝ, F) I σ y) :
    σ '' s =ᵐ[riemannianVolume I M] σ '' t := by
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have hnull : IsNullSet 𝓘(ℝ, F) (s \ t) :=
    (isNullSet_modelWithCornersSelf_iff μ).2 (ae_subset.1 htae.symm.subset)
  have hz : riemannianVolume I M (σ '' (s \ t)) = 0 :=
    (hnull.image_of_mdifferentiableOn hdim fun y hy ↦
      (hσ y hy.1).mdifferentiableWithinAt).riemannianVolume_eq_zero
  refine eventuallyEqSet_iff.2 ?_
  have hst := ae_subset.2 (measure_mono_null (subset_image_sdiff σ s t) hz)
  filter_upwards [hst] with y hy
  exact ⟨hy, fun h ↦ image_mono hts h⟩

/-- An injective map differentiable at every point of a null-measurable carrier `s` has a
null-measurable image when the target dimension is at least the source dimension. -/
theorem nullMeasurableSet_image_of_injOn_mdifferentiableAt
    (hdim : Module.finrank ℝ V ≤ Module.finrank ℝ E) {σ : V → M} {s : Set V}
    (hs : NullMeasurableSet s volume) (hinj : InjOn σ s)
    (hσ : ∀ y ∈ s, MDifferentiableAt 𝓘(ℝ, V) I σ y) :
    NullMeasurableSet (σ '' s) (riemannianVolume I M) := by
  obtain ⟨t, hts, ht, htae⟩ := hs.exists_measurable_subset_ae_eq
  have : T2Space H := I.isClosedEmbedding.isEmbedding.t2Space
  have hm : MeasurableSet (σ '' t) :=
    ht.image_of_continuousOn_injOn_chartedSpace V H
      (fun y hy ↦ (hσ y (hts hy)).continuousAt.continuousWithinAt) (hinj.mono hts)
  exact ⟨σ '' t, hm, image_ae_eq_image_of_subset_of_mdifferentiableAt hdim hts htae hσ⟩

omit [FiniteDimensional ℝ F] in
/-- Change of variables on a null-measurable injective carrier for a map differentiable
at every point of the carrier. The basis is arbitrary, and the nonnegative weight need not
be measurable. -/
theorem _root_.Module.Basis.setLIntegral_riemannianVolume_image_of_injOn₀
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ F)
    (hdim : Module.finrank ℝ F = Module.finrank ℝ E) {f : F → M} {s : Set F}
    (hs : NullMeasurableSet s b.addHaar) (hinj : InjOn f s)
    (hf : ∀ x ∈ s, MDifferentiableAt 𝓘(ℝ, F) I f x) (φ : M → ℝ≥0∞) :
    ∫⁻ y in f '' s, φ y ∂riemannianVolume I M =
      ∫⁻ x in s, ENNReal.ofReal (riemannianJacobian (I := I) b f x) * φ (f x) ∂b.addHaar := by
  have : FiniteDimensional ℝ F := b.finiteDimensional_of_finite
  obtain ⟨t, hts, ht, htae⟩ := hs.exists_measurable_subset_ae_eq
  have heq := image_ae_eq_image_of_subset_of_mdifferentiableAt hdim.le hts htae hf
  rw [setLIntegral_congr heq, ← setLIntegral_congr htae]
  exact b.setLIntegral_riemannianVolume_image_of_injOn hdim ht (hinj.mono hts)
    (fun x hx ↦ hf x (hts hx)) φ

/-- The volume of the image of an injective map differentiable at every point of a
null-measurable carrier equals the Riemannian Jacobian integral in equal dimensions. -/
theorem riemannianVolume_image_eq_setLIntegral_riemannianJacobian_of_injOn
    (hdim : Module.finrank ℝ V = Module.finrank ℝ E) {σ : V → M} {s : Set V}
    (hs : NullMeasurableSet s volume) (hinj : InjOn σ s)
    (hσ : ∀ y ∈ s, MDifferentiableAt 𝓘(ℝ, V) I σ y) :
    riemannianVolume I M (σ '' s) =
      ∫⁻ y in s, ENNReal.ofReal (riemannianJacobian (I := I)
        (stdOrthonormalBasis ℝ V).toBasis σ y) := by
  simpa only [setLIntegral_one, OrthonormalBasis.addHaar_eq_volume, mul_one] using
    (stdOrthonormalBasis ℝ V).toBasis.setLIntegral_riemannianVolume_image_of_injOn₀
      hdim (by simpa only [OrthonormalBasis.addHaar_eq_volume] using hs) hinj hσ (fun _ ↦ 1)

/-- An injective map differentiable at every point of a null-measurable carrier `s`, between
spaces of equal dimension, has image volume at least `c ^ n * volume s` if its differential
stretches every vector by at least the nonnegative factor `c`, where `n` is the dimension. -/
theorem le_riemannianVolume_image_of_le_norm_mfderiv
    (hdim : Module.finrank ℝ V = Module.finrank ℝ E) {σ : V → M} {s : Set V}
    (hs : NullMeasurableSet s volume) (hinj : InjOn σ s)
    (hσ : ∀ y ∈ s, MDifferentiableAt 𝓘(ℝ, V) I σ y) {c : ℝ≥0}
    (hc : ∀ y ∈ s, ∀ v : V, (c : ℝ) * ‖v‖ ≤ ‖mfderiv 𝓘(ℝ, V) I σ y v‖) :
    ENNReal.ofReal ((c : ℝ) ^ Module.finrank ℝ V) * volume s ≤
      riemannianVolume I M (σ '' s) := by
  rw [riemannianVolume_image_eq_setLIntegral_riemannianJacobian_of_injOn hdim hs hinj hσ,
    ← setLIntegral_const]
  refine lintegral_mono_ae ((ae_restrict_mem₀ hs).mono fun y hy ↦ ?_)
  rw [riemannianJacobian_eq_normDet]
  exact ENNReal.ofReal_le_ofReal
    (LinearMap.pow_finrank_le_normDet_of_mul_norm_le _ c.val_nonneg (hc y hy))

/-- An injective map differentiable at every point of a null-measurable carrier `s`, between
spaces of equal dimension, has image volume at most `C ^ n * volume s` if its differential
stretches every vector by at most the real factor `C`, where `n` is the dimension. -/
theorem riemannianVolume_image_le_of_norm_mfderiv_le
    (hdim : Module.finrank ℝ V = Module.finrank ℝ E) {σ : V → M} {s : Set V}
    (hs : NullMeasurableSet s volume) (hinj : InjOn σ s)
    (hσ : ∀ y ∈ s, MDifferentiableAt 𝓘(ℝ, V) I σ y) {C : ℝ}
    (hC : ∀ y ∈ s, ∀ v : V, ‖mfderiv 𝓘(ℝ, V) I σ y v‖ ≤ C * ‖v‖) :
    riemannianVolume I M (σ '' s) ≤ ENNReal.ofReal (C ^ Module.finrank ℝ V) * volume s := by
  rw [riemannianVolume_image_eq_setLIntegral_riemannianJacobian_of_injOn hdim hs hinj hσ,
    ← setLIntegral_const]
  refine lintegral_mono_ae ((ae_restrict_mem₀ hs).mono fun y hy ↦ ?_)
  rw [riemannianJacobian_eq_normDet]
  exact ENNReal.ofReal_le_ofReal (LinearMap.normDet_le_pow_finrank_of_norm_le _ (hC y hy))

end TauCeti
