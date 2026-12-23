/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Hausdorff
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

/-!
# Hausdorff measure for pullback Riemannian metrics

An injectively immersed measurable patch has the same normalized Hausdorff measure as its
Riemannian volume for the metric pulled back from the Euclidean target.
-/

public noncomputable section

open Bundle Function MeasureTheory Module Set
open scoped ContDiff ENNReal InnerProductSpace Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] {n : ℕ∞ω}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

local notation "𝓘V" => 𝓘(ℝ, V)

/-- The normalized Hausdorff measure of an injectively immersed patch equals its volume for
the pullback of the Euclidean metric. -/
theorem euclideanHausdorffMeasure_image_eq_riemannianVolume_pullback
    (g : ContMDiffRiemannianMetric 𝓘V n V (fun y : V ↦ TangentSpace 𝓘V y))
    (hg : ∀ y (v w : TangentSpace 𝓘V y), g.inner y v w = ⟪v, w⟫_ℝ)
    {f : M → V} (hf : ContMDiff I 𝓘V (n + 1) f)
    (hD : ∀ x, Injective (mfderiv I 𝓘V f x))
    {s : Set M} (hs : MeasurableSet s) (hi : InjOn f s) :
    let g' := g.pullback f hf hD
    μHE[finrank ℝ E] (f '' s) =
      riemannianVolume I (WithMetric g') (WithMetric.ofWithMetric ⁻¹' s) := by
  intro g'
  let s' : Set (WithMetric g') := WithMetric.ofWithMetric ⁻¹' s
  have hs' : MeasurableSet s' := hs.preimage WithMetric.continuous_ofWithMetric.measurable
  have hi' : InjOn (f ∘ WithMetric.ofWithMetric) s' :=
    hi.comp WithMetric.ofWithMetric_injective.injOn fun _ hx ↦ hx
  have hinner (x : WithMetric g') (v w : TangentSpace I x) :
      ⟪mfderiv I 𝓘V (f ∘ WithMetric.ofWithMetric) x v,
        mfderiv I 𝓘V (f ∘ WithMetric.ofWithMetric) x w⟫_ℝ = ⟪v, w⟫_ℝ := by
    rw [WithMetric.mfderiv_comp_ofWithMetric, WithMetric.inner_def,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    change _ = (g.pullback f hf hD).inner _ _ _
    rw [ContMDiffRiemannianMetric.pullback_inner, hg]
  have hvol := euclideanHausdorffMeasure_image_eq_riemannianVolume_of_inner_mfderiv
    (I := I) hs' hi' (fun x _ ↦ hinner x)
  rw [image_comp] at hvol
  have hsurj : Surjective (WithMetric.ofWithMetric : WithMetric g' → M) :=
    fun x ↦ ⟨WithMetric.toWithMetric g' x, rfl⟩
  rwa [hsurj.image_preimage s] at hvol

end TauCeti
