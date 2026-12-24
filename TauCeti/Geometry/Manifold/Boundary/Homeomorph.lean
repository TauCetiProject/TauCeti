/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

import TauCeti.Geometry.Manifold.Boundary.Invariance

/-!
# Images of manifold boundaries under homeomorphisms

The pointwise invariance of the boundary under open partial homeomorphisms yields the set equality
`Homeomorph.image_boundary` by expressing image membership through the inverse homeomorphism.
-/

public section

open Set Module

namespace Homeomorph

/-- A homeomorphism between charted spaces modelled with corners on normed spaces of the same finite
dimension maps the boundary onto the boundary. -/
theorem image_boundary {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E H E' H' : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] [TopologicalSpace H]
    [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [FiniteDimensional 𝕜 E'] [TopologicalSpace H']
    {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
    (e : M ≃ₜ N) (I : ModelWithCorners 𝕜 E H) (I' : ModelWithCorners 𝕜 E' H')
    (hfinrank : finrank 𝕜 E = finrank 𝕜 E') : e '' I.boundary M = I'.boundary N := by
  rw [e.image_eq_preimage_symm]
  refine Set.ext fun y ↦ ?_
  have hy : y ∈ e.symm.toOpenPartialHomeomorph.source := by
    simp only [toOpenPartialHomeomorph_source, mem_univ]
  simpa only [mem_preimage, ModelWithCorners.boundary, mem_ofPred_eq, toOpenPartialHomeomorph_apply]
    using (e.symm.toOpenPartialHomeomorph.isBoundaryPoint_iff I' I hfinrank.symm hy).symm

end Homeomorph
