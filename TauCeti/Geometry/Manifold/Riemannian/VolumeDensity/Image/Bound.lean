/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Giada Franz, The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
public import TauCeti.MeasureTheory.Function.LusinN.Basic
import TauCeti.Analysis.InnerProductSpace.NormDet.Basic
import TauCeti.Geometry.Manifold.Measure.Differentiable
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null
import TauCeti.MeasureTheory.Function.LusinN.MeasurableImage

/-!
# Riemannian volume of an image under a differential bound

Differential bounds on an injective parametrization give two-sided bounds on its Riemannian
image volume by change of variables.

## Main results

* `MDifferentiableOn.hasLusinN` and `TauCeti.nullMeasurableSet_image_of_mdifferentiableOn`:
  a map differentiable within a set preserves null sets and null-measurable sets there
  when the target dimension is at least the source dimension.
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

/-- A map differentiable within `s` has property (N) from Haar measure to Riemannian
volume when the target dimension is at least the source dimension. -/
theorem _root_.MDifferentiableOn.hasLusinN {σ : F → M} {s : Set F}
    (hσ : MDifferentiableOn 𝓘(ℝ, F) I σ s) (hdim : Module.finrank ℝ F ≤ Module.finrank ℝ E)
    (μ : Measure F) [μ.IsAddHaarMeasure] : HasLusinN σ s μ (riemannianVolume I M) := by
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  refine hasLusinN_def.mpr fun u hu h0 ↦ ?_
  have hnull := (isNullSet_modelWithCornersSelf_iff μ).2 h0
  exact (hnull.image_of_mdifferentiableOn hdim (hσ.mono hu)).riemannianVolume_eq_zero

/-- A map differentiable within a null-measurable set has null-measurable image
when the target dimension is at least the source dimension. -/
theorem nullMeasurableSet_image_of_mdifferentiableOn
    (hdim : Module.finrank ℝ F ≤ Module.finrank ℝ E) {σ : F → M} {s : Set F}
    {μ : Measure F} [μ.IsAddHaarMeasure] (hs : NullMeasurableSet s μ)
    (hσ : MDifferentiableOn 𝓘(ℝ, F) I σ s) :
    NullMeasurableSet (σ '' s) (riemannianVolume I M) := by
  have : T1Space H := I.isClosedEmbedding.isEmbedding.t1Space
  have := I.secondCountableTopology
  have := ChartedSpace.t1Space H M
  have := ChartedSpace.secondCountable_of_lindelof H M
  exact (hσ.hasLusinN hdim μ).nullMeasurableSet_image hs (hσ.continuousOn.aemeasurable₀ hs)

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
  have hd : MDifferentiableOn 𝓘(ℝ, F) I f s := fun x hx ↦ (hf x hx).mdifferentiableWithinAt
  have heq := ((hd.hasLusinN hdim.le _).image_ae_eq_image_of_subset hts htae).symm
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
