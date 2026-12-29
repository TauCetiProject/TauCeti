/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.BoundaryDistance
public import TauCeti.Examples.Combinatorics.CombinatorialMap.LocallyFinite

/-!
# The boundary distance on the bi-infinite path

On the bi-infinite path, let `ρ` be the dart from `0` to `1`. Its face is infinite and visits every
vertex, so every dart is at boundary distance `0`. The iterates `φ^i ρ` with `i ≥ 0` visit only the
vertices `0, 1, 2, …`, and the least distance from one of them to the vertex `-1` is `1`. So the
boundary distance cannot in general be computed from the forward iterates when the face is infinite.
-/

public section

namespace TauCeti.Examples.BoundaryDistance

open TauCeti.CombinatorialMap TauCeti.Examples.LocallyFiniteMap

/-- Every dart of the bi-infinite path is at boundary distance `0` from each of the two faces. -/
theorem boundaryDist_line (ρ d : ℤ × Bool) : line.boundaryDist ρ d = 0 :=
  boundaryDist_eq_zero_iff.2 <| line.mem_boundaryVertices.2
    ⟨(d.1, ρ.2), faceOf_line_eq_iff.2 rfl, vertexOf_line_eq_iff.2 rfl⟩

/-- The least distance from a forward iterate of the dart from `0` to `1` to the vertex `-1` is
`1`, although this vertex is on the face of the dart. -/
theorem iInf_rootDist_iterate_line (b : Bool) :
    ⨅ i : ℕ, line.rootDist (line.facePerm^[i] (0, true)) (-1, b) = 1 := by
  have hit (i : ℕ) : line.facePerm^[i] (0, true) = ((i : ℤ), true) := by
    simpa [← Equiv.Perm.coe_pow] using line_facePerm_zpow_apply i 0 true
  refine le_antisymm (iInf_le_of_le 0 ?_) (le_iInf fun i ↦ ?_)
  · calc line.rootDist (line.facePerm^[0] (0, true)) (-1, b)
      _ = line.rootDist (0, false) (line.α (0, false)) :=
        line.rootDist_congr (vertexOf_line_eq_iff.2 rfl) (vertexOf_line_eq_iff.2 (by simp))
      _ ≤ 1 := line.rootDist_α_le_one _
  · rw [hit, Order.one_le_iff_pos, pos_iff_ne_zero, Ne, rootDist_eq_zero_iff, vertexOf_line_eq_iff]
    dsimp only
    omega

end TauCeti.Examples.BoundaryDistance
