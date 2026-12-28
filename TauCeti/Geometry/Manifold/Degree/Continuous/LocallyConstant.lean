/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Degree.Continuous
import TauCeti.Geometry.Manifold.MappingSpace

/-!
# The mapping degree is locally constant on the space of continuous maps

Let `M` be a compact boundaryless manifold and `N` a connected boundaryless manifold of the same
dimension, both oriented. The mapping degree `TauCeti.continuousDegree o o' f` of a continuous map
`f : C(M, N)` is unchanged under homotopies, that is, along paths of `C(M, N)`. For the compact-open
topology `C(M, N)` is locally path-connected
(`ContinuousMap.locallyPathConnectedSpace_of_isManifold`), so the degree is locally constant on it
(`TauCeti.isLocallyConstant_continuousDegree`): maps which are uniformly close have the same degree.
In particular the degree passes to limits of uniformly convergent sequences of maps.

This is the local constancy of the degree in the map. The local constancy of the signed count of
preimages in the regular value is `TauCeti.eventually_isRegularValue_and_degreeAtRegularValue_eq`.

## References

* J. W. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  §5.
* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976,
  Chapter 5, §1.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti

variable {E E' H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N] [SigmaCompactSpace N]
  [ConnectedSpace N] {k : ℕ}

/-- **The mapping degree is locally constant.** For oriented boundaryless manifolds `M` and `N` of
the same dimension, `M` compact and `N` connected, the mapping degree is a locally constant function
on the space `C(M, N)` of continuous maps with the compact-open topology. -/
theorem isLocallyConstant_continuousDegree (o : Manifold.Orientation I M (Fin k))
    (o' : Manifold.Orientation J N (Fin k)) :
    IsLocallyConstant (continuousDegree o o' : C(M, N) → ℤ) := by
  have := ContinuousMap.locallyPathConnectedSpace_of_isManifold M N J
  exact (IsLocallyConstant.iff_exists_open _).2 fun f ↦
    ⟨pathComponent f, IsOpen.pathComponent f, mem_pathComponent_self f, fun _ hg ↦
      (continuousDegree_eq_of_joined o o' hg).symm⟩

end TauCeti
