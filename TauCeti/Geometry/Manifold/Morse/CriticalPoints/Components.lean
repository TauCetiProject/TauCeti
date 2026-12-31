/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Geometry.Manifold.Topology

/-!
# Critical points in the path components of a compact manifold

Every path component of a compact boundaryless manifold is open and closed, hence itself a compact
boundaryless manifold, and so contains a critical point of any real function
(`TauCeti.exists_mem_criticalPoints_joined`). Consequently a space is path connected if a map from
such a manifold meets every path component and sends the critical points of some function into one
path component (`TauCeti.pathConnectedSpace_of_forall_criticalPoints_joined`).

## Main results

* `TauCeti.exists_mem_criticalPoints_joined`: every path component of a compact boundaryless
  manifold contains a critical point of any real function.
* `TauCeti.pathConnectedSpace_of_forall_criticalPoints_joined`: path connectedness of the target of
  a map which meets every path component and sends all critical points to one path component.
-/

public section

open scoped Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [BoundarylessManifold I M] [CompactSpace M]

/-- Every path component of a compact boundaryless manifold `M` contains a critical point of any
function `f : M → ℝ`: it is itself a compact manifold, being open and closed in `M`
(`TauCeti.criticalPoints_nonempty`). -/
theorem exists_mem_criticalPoints_joined (f : M → ℝ) (x : M) :
    ∃ m ∈ criticalPoints I f, Joined x m := by
  have := I.locallyPathConnectedSpace_of_chartedSpace M
  let U : TopologicalSpace.Opens M := ⟨pathComponent x, .pathComponent x⟩
  have : Nonempty U := ⟨x, mem_pathComponent_self x⟩
  have : CompactSpace U := isCompact_iff_compactSpace.1 (IsClosed.pathComponent x).isCompact
  obtain ⟨m, hm⟩ := criticalPoints_nonempty (I := I) (f := (f ∘ Subtype.val : U → ℝ))
  exact ⟨m, mem_criticalPoints_comp_subtypeVal.1 hm, m.property⟩

/-- Let `θ` be a map out of a compact boundaryless manifold `M` which meets every path component of
`Y` and sends all the critical points of a function `f` on `M` into the path component of a point
`y₀`. Then `Y` is path connected, since every path component of `M` contains a critical point of `f`
(`TauCeti.exists_mem_criticalPoints_joined`). -/
theorem pathConnectedSpace_of_forall_criticalPoints_joined {f : M → ℝ} {Y : Type*}
    [TopologicalSpace Y] {θ : C(M, Y)} {y₀ : Y}
    (hθ : ∀ x : criticalPoints I f, Joined (θ x) y₀) (hY : ∀ y, ∃ x, Joined (θ x) y) :
    PathConnectedSpace Y := by
  have key (y : Y) : Joined y₀ y := by
    obtain ⟨x, hx⟩ := hY y
    obtain ⟨m, hm, hxm⟩ := exists_mem_criticalPoints_joined (I := I) f x
    exact (hθ ⟨m, hm⟩).symm.trans <| (hxm.map θ.continuous).symm.trans hx
  exact ⟨⟨y₀⟩, fun y z ↦ (key y).symm.trans (key z)⟩

end TauCeti
