/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import TauCeti.Geometry.Manifold.Riemannian.LieGroup.LeftInvariant
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# Riemannian volume on a Lie group is Haar for an invariant metric

On a Lindelöf group with a real `C^1` manifold structure, the volume of a Riemannian metric
invariant under left translations is a left Haar measure. Neither smoothness nor continuity of the
group operations is assumed: tangent maps preserving the inner product force each left translation
to be differentiable. The additive version gives an additive Haar measure on an additive group.
Likewise, the volume of a metric invariant under right translations is right invariant.

Every finite-dimensional Lindelöf Lie group has a left-invariant metric, so it has a Riemannian
metric whose volume is a left Haar measure
(`TauCeti.exists_riemannianBundle_isHaarMeasure_riemannianVolume`).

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

section Invariant

variable [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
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

end Invariant

omit [IsManifold I 1 G] in
/-- A finite-dimensional Lindelöf `C^n` Lie group has a `C^m` Riemannian metric whose volume is a
left Haar measure when `m + 1 ≤ n`. In particular `1 ≤ n`, so `G` is a `C^1` manifold; the volume is
stated with this structure. -/
theorem exists_riemannianBundle_isHaarMeasure_riemannianVolume {m n : ℕ∞ω} [LieGroup I n G]
    (hmn : m + 1 ≤ n) :
    ∃ (_ : IsManifold I 1 G) (_ : RiemannianBundle fun x : G ↦ TangentSpace I x)
      (_ : IsContMDiffRiemannianBundle I m E fun x : G ↦ TangentSpace I x)
      (_ : IsContinuousRiemannianBundle E fun x : G ↦ TangentSpace I x),
      (riemannianVolume I G).IsHaarMeasure := by
  have hG : IsManifold I 1 G := .of_le (le_add_self.trans hmn)
  refine ⟨hG, ?_⟩
  obtain ⟨g, hg⟩ := exists_leftInvariantMetric (I := I) (G := G) hmn
  let : RiemannianBundle (fun x : G ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle I m E (fun x : G ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  have : IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := m)
  exact ⟨_, ‹_›, ‹_›, isHaarMeasure_riemannianVolume_of_inner_mfderiv_mul_left hg⟩

end TauCeti
