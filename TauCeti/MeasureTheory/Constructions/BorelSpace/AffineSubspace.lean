/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Measurability of affine subspaces

Over a complete nontrivially normed field, an affine subspace with finite-dimensional direction
is closed, hence measurable whenever the ambient space has measurable open sets.
-/

public section

namespace AffineSubspace

/-- An affine subspace with finite-dimensional direction is measurable. -/
theorem measurableSet_of_finiteDimensional {𝕜 V P : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [MetricSpace P] [NormedAddTorsor V P] [MeasurableSpace P] [OpensMeasurableSpace P]
    (s : AffineSubspace 𝕜 P) [FiniteDimensional 𝕜 s.direction] : MeasurableSet (s : Set P) :=
  s.isClosed_of_finiteDimensional.measurableSet

end AffineSubspace
