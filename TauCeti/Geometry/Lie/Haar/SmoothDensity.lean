/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Geometry.Manifold.Measure.SmoothDensity
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Geometry.Manifold.Riemannian.LieGroup.Haar
import TauCeti.Geometry.Manifold.Riemannian.LieGroup.LeftInvariant
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity

/-!
# Haar measure on a Lie group has a smooth positive density

In every chart of a second countable real Lie group, a left Haar measure has a smooth positive
density with respect to Lebesgue measure (`TauCeti.HasSmoothPositiveDensity`). By uniqueness of Haar
measure it suffices to find one Haar measure with this property, and the volume of a left-invariant
Riemannian metric is one.

## Main results

* `TauCeti.hasSmoothPositiveDensity_of_isHaarMeasure`.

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

end TauCeti
