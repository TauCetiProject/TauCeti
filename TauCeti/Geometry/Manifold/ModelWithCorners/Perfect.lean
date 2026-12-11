/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Topology.Perfect
import Mathlib.Topology.Algebra.Module.PerfectSpace
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Topology.Perfect

/-!
# Manifolds modelled on nontrivial normed spaces are perfect spaces

Every charted space over a `ModelWithCorners` on a nontrivial normed space has no isolated points
(`ModelWithCorners.perfectSpace`), even when the model has boundary or corners and without any
Hausdorff assumption on the manifold: the range of the model is the closure of its open interior in
the perfect space `E`, hence perfect, and `I` is a topological embedding onto that range.
-/

public section

namespace ModelWithCorners

/-- Every manifold modelled on a nontrivial normed space is a perfect space (has no isolated
points), even if it has boundary or corners or is not Hausdorff. -/
protected theorem perfectSpace {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Nontrivial E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] : PerfectSpace M := by
  have : PerfectSpace E := perfectSpace_of_module 𝕜 E
  have : PerfectSpace H :=
    I.isClosedEmbedding.perfect_range.1
      (I.range_eq_closure_interior ▸ isOpen_interior.perfect_closure)
  exact ChartedSpace.perfectSpace (H := H)

end ModelWithCorners
