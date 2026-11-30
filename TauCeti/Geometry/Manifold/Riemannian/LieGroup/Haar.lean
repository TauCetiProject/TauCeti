/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.LieGroup.LeftInvariant
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# Riemannian volume on a Lie group is Haar for a left-invariant metric

On a Lindelöf real Lie group, the volume of a Riemannian metric invariant under
left translations is a left Haar measure.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176,
  2018, Chapters 2 and 3.
-/

public section

open Bundle Manifold MeasureTheory
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable [LindelofSpace G] [MeasurableSpace G] [BorelSpace G]
  [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace I x)]

/-- The Riemannian volume of a left-invariant metric is a left Haar measure. -/
theorem isHaarMeasure_riemannianVolume_of_mul_left
    (h : ∀ (g x : G) (u v : TangentSpace I x),
      ⟪mfderiv I I (g * ·) x u, mfderiv I I (g * ·) x v⟫_ℝ = ⟪u, v⟫_ℝ) :
    (riemannianVolume I G).IsHaarMeasure := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  refine { toIsMulLeftInvariant := ⟨fun g ↦ ?_⟩ }
  exact ((Homeomorph.mulLeft g).measurePreserving_riemannianVolume (I := I) (I' := I)
    (h g)).map_eq

end TauCeti
