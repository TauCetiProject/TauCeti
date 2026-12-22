/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Distance

/-! # Riemannian isometries preserve intrinsic ball volume -/

public section

open Bundle Manifold MeasureTheory
open scoped ENNReal Manifold

namespace TauCeti.RiemannianIsometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold J 1 N]
  [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]
  [LindelofSpace N] [MeasurableSpace N] [BorelSpace N]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
  [RiemannianBundle (TangentSpace J : N → Type _)]
  [IsContinuousRiemannianBundle F (TangentSpace J : N → Type _)]

/-- An isometry preserves the Riemannian volume of every intrinsic open ball. -/
theorem riemannianVolume_riemannianEDist_lt (Φ : RiemannianIsometry I J M N)
    (x : M) (r : ℝ≥0∞) :
    riemannianVolume J N {y | riemannianEDist J y (Φ x) < r} =
      riemannianVolume I M {y | riemannianEDist I y x < r} := by
  have hOpen : IsOpen {y | riemannianEDist J y (Φ x) < r} := by
    convert TauCeti.Manifold.isOpen_setOfPred_riemannianEDist_lt J (Φ x) r using 1
    ext y
    simp only [Set.mem_ofPred_eq]
    exact Iff.of_eq (congrArg (· < r) riemannianEDist_comm)
  symm
  simpa only [Set.preimage_ofPred_eq, Φ.riemannianEDist_eq] using
    Φ.measurePreserving_riemannianVolume.measure_preimage hOpen.measurableSet.nullMeasurableSet

end TauCeti.RiemannianIsometry
