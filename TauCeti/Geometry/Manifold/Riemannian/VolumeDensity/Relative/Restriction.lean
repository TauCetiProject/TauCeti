/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Relative.Volume
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Restriction
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric
public import TauCeti.Geometry.Manifold.ChartedSpace

/-!
# Relative volume on open domains

The relative volume of the restricted metrics is the integral of the ambient relative-volume
integrand over the open domain. This gives localization to any open domain containing the
support of the volume change. The common-support results for families agreeing with a fixed map
off one closed subset of the manifold interior are in
`TauCeti.Geometry.Manifold.IsManifold.Interior.Boundary`.
-/

public section

open Bundle Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ContDiff Manifold

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [LindelofSpace M] {n n' : ℕ∞ω}
  (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
  (g' : ContMDiffRiemannianMetric I n' E (fun x : M ↦ TangentSpace I x)) (U : Opens M)

/-- The relative volume on an open submanifold is the integral of the ambient relative-volume
integrand over that domain. -/
theorem relativeVolume_restrictOpenTangentSpace_eq_setIntegral :
    let _ := I.secondCountableTopology
    let _ := ChartedSpace.secondCountable_of_lindelof H M
    relativeVolume (g.restrictOpenTangentSpace U) (g'.restrictOpenTangentSpace U) =
      ∫ x in WithMetric.ofWithMetric ⁻¹' (U : Set M),
        (relativeVolumeDensity g g' x.ofWithMetric - 1) ∂riemannianVolume I (WithMetric g) := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_lindelof H M
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let gU := g.restrictOpenTangentSpace U
  let : RiemannianBundle (fun x : U ↦ TangentSpace I x) := ⟨gU.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : U ↦ TangentSpace I x) :=
    instIsContinuousRiemannianBundle gU.toContinuousRiemannianMetric
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  let φ : M → ℝ := fun x ↦ relativeVolumeDensity g g' x - 1
  calc
    _ = ∫ x : U, φ x.val ∂riemannianVolume I U := by
      rw [relativeVolume_def]
      simp only [relativeVolumeDensity_restrictOpenTangentSpace]
      exact WithMetric.integral_comp_ofWithMetric gU fun x : U ↦ φ x.val
    _ = ∫ x in (U : Set M), φ x ∂riemannianVolume I M := by
      rw [g.riemannianVolume_restrictOpenTangentSpace U]
      exact integral_subtype_comap (μ := riemannianVolume I M) U.isOpen.measurableSet φ
    _ = _ := ((WithMetric.measurePreserving_ofWithMetric g).setIntegral_preimage_emb
      (WithMetric.measurableEmbedding_ofWithMetric g) φ (U : Set M)).symm

/-- Restriction preserves the relative volume if the ambient relative density is one almost
everywhere outside the domain, with respect to the reference volume. -/
theorem relativeVolume_restrictOpenTangentSpace_eq_of_ae_compl_relativeVolumeDensity_eq_one
    (hU : ∀ᵐ x ∂riemannianVolume I (WithMetric g),
      x.ofWithMetric ∉ (U : Set M) → relativeVolumeDensity g g' x.ofWithMetric = 1) :
    let _ := I.secondCountableTopology
    let _ := ChartedSpace.secondCountable_of_lindelof H M
    relativeVolume (g.restrictOpenTangentSpace U) (g'.restrictOpenTangentSpace U) =
      relativeVolume g g' := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_lindelof H M
  dsimp only
  rw [relativeVolume_restrictOpenTangentSpace_eq_setIntegral g g' U, relativeVolume_def]
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [hU] with x hx hxc using sub_eq_zero.mpr (hx hxc)

end Bundle.ContMDiffRiemannianMetric
