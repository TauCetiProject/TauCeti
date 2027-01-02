/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.MoebiusBand
public import TauCeti.Geometry.Manifold.Orientation.ProdFactor

/-!
# Consumers of orientability of product factors

The product of the Möbius band with any nonempty manifold is nonorientable, since an orientation
of the product would restrict to an orientation of the Möbius-band factor.
-/

public section

noncomputable section

open scoped Manifold

namespace TauCeti.MoebiusBand

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I 1 N] [FiniteDimensional ℝ E]

/-- The product of the Möbius band with any nonempty manifold is nonorientable. -/
theorem not_orientable_prod [Nonempty N] :
    ¬ Orientable ((𝓘(ℝ).prod 𝓘(ℝ)).prod I) (MoebiusBand × N) :=
  fun h ↦ not_orientable (orientable_left_of_prod h)

end TauCeti.MoebiusBand
