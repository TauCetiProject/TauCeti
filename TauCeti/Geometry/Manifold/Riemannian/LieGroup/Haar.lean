/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# Riemannian volume on a Lie group is Haar for an invariant metric

On a Lindelöf group with a real `C^1` manifold structure, the volume of a Riemannian metric
invariant under left translations is a left Haar measure. Neither smoothness nor continuity of the
group operations is assumed: tangent maps preserving the inner product force each left translation
to be differentiable. The additive version gives an additive Haar measure on an additive group.
Likewise, the volume of a metric invariant under right translations is right invariant.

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
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [IsManifold I 1 G]
  [LindelofSpace G] [MeasurableSpace G] [BorelSpace G]
  [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace I x)]

/-- The Riemannian volume of a left-invariant metric is a left Haar measure. -/
@[to_additive /-- The Riemannian volume of a translation-invariant metric on an additive group is
an additive Haar measure. -/]
theorem isHaarMeasure_riemannianVolume_of_inner_mfderiv_mul_left
    (h : ∀ (g x : G) (u v : TangentSpace I x),
      ⟪mfderiv I I (g * ·) x u, mfderiv I I (g * ·) x v⟫_ℝ = ⟪u, v⟫_ℝ) :
    (riemannianVolume I G).IsHaarMeasure := by
  refine { toIsMulLeftInvariant := ⟨fun g ↦ ?_⟩ }
  rw [riemannianVolume_map_eq_restrict_range_of_inner_mfderiv (mul_right_injective g) (h g) rfl,
    (mul_left_surjective g).range_eq, Measure.restrict_univ]

/-- The Riemannian volume of a right-invariant metric is right invariant. -/
@[to_additive /-- The Riemannian volume of a metric on an additive group that is invariant under
right translations is right invariant. -/]
theorem isMulRightInvariant_riemannianVolume_of_inner_mfderiv_mul_right
    (h : ∀ (g x : G) (u v : TangentSpace I x),
      ⟪mfderiv I I (· * g) x u, mfderiv I I (· * g) x v⟫_ℝ = ⟪u, v⟫_ℝ) :
    (riemannianVolume I G).IsMulRightInvariant := by
  refine ⟨fun g ↦ ?_⟩
  rw [riemannianVolume_map_eq_restrict_range_of_inner_mfderiv (mul_left_injective g) (h g) rfl,
    (mul_right_surjective g).range_eq, Measure.restrict_univ]

end TauCeti
