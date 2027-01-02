/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Geometry.Lie.Interior
public import TauCeti.Geometry.Lie.TransContinuousLinearEquiv
public import TauCeti.Geometry.Manifold.Measure.SmoothDensity
public import TauCeti.Geometry.Manifold.ModelTransport.Interior
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Geometry.Lie.Basic
import TauCeti.Geometry.Manifold.Riemannian.LieGroup.Haar
import TauCeti.Geometry.Manifold.Riemannian.LieGroup.LeftInvariant
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity

/-!
# Haar measure on a Lie group has a smooth positive density

In every chart of a second countable real Lie group, a left Haar measure has a smooth positive
density with respect to Lebesgue measure (`TauCeti.HasSmoothPositiveDensity`). By uniqueness of Haar
measure it suffices to find one Haar measure with this property, and the volume of a left-invariant
Riemannian metric is one.

For a σ-compact Lie group `G` whose model `I` may have corners, the same holds after passing to the
copy of `G` with charts in a vector space `F` isomorphic to the model vector space.

## Main results

* `TauCeti.hasSmoothPositiveDensity_of_isHaarMeasure`: the density in charts with values in the
  model vector space.
* `TauCeti.hasSmoothPositiveDensity_map_interiorDiffeomorphOfContinuousLinearEquiv`: the density on
  the copy of a Lie group with charts in another vector space.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, second edition, Progress in Mathematics 140,
  Birkhäuser, 2002, Chapter VIII, §2.
-/

public section

open Bundle MeasureTheory

open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- **A left Haar measure on a second countable Lie group has a smooth positive density**: it is a
positive multiple of the Riemannian volume of a left-invariant metric. -/
theorem hasSmoothPositiveDensity_of_isHaarMeasure (μ : Measure G) [μ.IsHaarMeasure] :
    HasSmoothPositiveDensity E μ := by
  have : IsManifold 𝓘(ℝ, E) 1 G := .of_le (n := ∞) (by simp)
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace E G
  obtain ⟨g, hg⟩ := exists_leftInvariantMetric (I := 𝓘(ℝ, E)) (G := G) (m := ∞) (n := ∞) le_rfl
  let : RiemannianBundle (fun x : G ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : G ↦ TangentSpace 𝓘(ℝ, E) x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  have : IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  have : (riemannianVolume 𝓘(ℝ, E) G).IsHaarMeasure :=
    isHaarMeasure_riemannianVolume_of_inner_mfderiv_mul_left hg
  have h := (hasSmoothPositiveDensity_riemannianVolume (E := E) (M := G)).withDensity
    (w := fun _ ↦ (μ.haarScalarFactor (riemannianVolume 𝓘(ℝ, E) G) : ℝ)) contMDiff_const
    fun _ ↦ Measure.haarScalarFactor_pos_of_isHaarMeasure _ _
  rw [Measure.isMulLeftInvariant_eq_smul μ (riemannianVolume 𝓘(ℝ, E) G)]
  rwa [withDensity_const, ENNReal.ofReal_coe_nnreal, ← ENNReal.smul_def] at h

section ModelTransport

attribute [local instance] ContMDiffMul.boundarylessManifold BoundarylessModel.interiorChartedSpace

/-- **Haar measure in another model space.** Let `G` be a σ-compact Lie group modelled through `I`
on `E'` and `e : E' ≃L[ℝ] E` a linear isomorphism. A left Haar measure on `G` has a smooth positive
density on the copy of `G` with charts in `E`. -/
theorem hasSmoothPositiveDensity_map_interiorDiffeomorphOfContinuousLinearEquiv
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E' H) {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [SigmaCompactSpace G] [MeasurableSpace G] [BorelSpace G] (e : E' ≃L[ℝ] E)
    [MeasurableSpace (BoundarylessModel (I.transContinuousLinearEquiv e) G)]
    [BorelSpace (BoundarylessModel (I.transContinuousLinearEquiv e) G)]
    (μ : Measure G) [μ.IsHaarMeasure] :
    HasSmoothPositiveDensity E
      (μ.map (BoundarylessModel.interiorDiffeomorphOfContinuousLinearEquiv I (M := G) e ∞)) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let N := BoundarylessModel (I.transContinuousLinearEquiv e) G
  let Φ : G ≃ₘ⟮I, 𝓘(ℝ, E)⟯ N := BoundarylessModel.interiorDiffeomorphOfContinuousLinearEquiv I e ∞
  let ψ : G ≃* N := { Φ.toEquiv with
    map_mul' x y := by
      have hΦ : ⇑Φ = BoundarylessModel.homeomorph (I.transContinuousLinearEquiv e) G :=
        BoundarylessModel.coe_interiorDiffeomorphOfContinuousLinearEquiv I e ∞
      simp only [Equiv.toFun_as_coe, Diffeomorph.coe_toEquiv, hΦ,
        BoundarylessModel.homeomorph_mul] }
  have : SigmaCompactSpace N := Φ.toHomeomorph.symm.isClosedEmbedding.sigmaCompactSpace
  have : IsTopologicalGroup N := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have : (μ.map Φ).IsHaarMeasure := ψ.isHaarMeasure_map μ Φ.continuous Φ.symm.continuous
  have : SecondCountableTopology N := ChartedSpace.secondCountable_of_sigmaCompact E N
  exact hasSmoothPositiveDensity_of_isHaarMeasure (μ.map Φ)

end ModelTransport

end TauCeti
