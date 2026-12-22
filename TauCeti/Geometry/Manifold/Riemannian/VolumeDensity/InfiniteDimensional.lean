/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import TauCeti.Geometry.Manifold.ModelWithCorners.Perfect
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.MeasureTheory.Function.Lp.InfiniteDimensional

/-!
# The `Lᵖ` spaces of a Riemannian volume are infinite dimensional

A nonempty Riemannian manifold of positive dimension is infinite, and its Riemannian volume is
locally finite and positive on nonempty open sets. So the spaces `Lᵖ(M)` of the Riemannian volume
are infinite dimensional (`TauCeti.not_finiteDimensional_Lp_riemannianVolume`).
-/

public section

open Bundle MeasureTheory
open scoped ENNReal Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The `Lᵖ` spaces of the Riemannian volume of a nonempty manifold of positive dimension are
infinite dimensional. -/
theorem not_finiteDimensional_Lp_riemannianVolume [Nonempty M] [Nontrivial E] (p : ℝ≥0∞) :
    ¬ FiniteDimensional ℝ (Lp ℝ p (riemannianVolume I M)) :=
  have := I.infinite_of_nontrivial (M := M)
  not_finiteDimensional_Lp_of_infinite ℝ _ p

end TauCeti
