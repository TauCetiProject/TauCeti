/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.DepthFirstWalk
import Mathlib.Tactic.NormNum
import TauCeti.Combinatorics.Tree.Plane.ForestContour
import TauCeti.Combinatorics.Tree.Plane.Mirror

/-!
# Examples of depth-first walks on plane trees

In the tree `smallTree`, whose root has two children, the first of which has one child, the walk
visits `[], [1], [1, 1], [1], [], [2], []`. The heights are `H = [0, 1, 2, 1]`, and the four
vertices are first visited at the steps `0, 1, 2, 5`, which are `2 * i - H_i`. At the step
`2 * 2 = 4` the contour is `0`, not `H_2 = 2`, so the correction `- H_i` is needed. The contour
has the value `1` at the steps `1`, `3` and `5`, at the vertices `[1]`, `[1]` and `[2]`: depths
do not determine vertices.

Between the first visits of `[1, 1]` and `[2]`, at the steps `2` and `5`, the least value of the
contour is `0`, the depth of the root, their most recent common ancestor, and the contour differs
from `H_2 = 2` by at most `|1 - 2| + 1 = 2`. This bound is attained at the step `4`.

The mirror image of `smallTree` has the reversed contour, but its heights `[0, 1, 1, 2]` are not
the reversed heights of `smallTree`, and its vertices are first visited at the steps `0, 1, 3, 4`.
-/

public section

namespace TauCeti.Examples.DepthFirstWalk

open PlaneTree

/-- The tree whose root has two children, the first of which has one child. -/
def smallTree : PlaneTree Unit := node () [node () [leaf ()], leaf ()]

example : smallTree.contourAddresses = [[], [1], [1, 1], [1], [], [2], []] := by
  simp [smallTree]

example : smallTree.contour = [0, 1, 2, 1, 0, 1, 0] := by
  simp [smallTree]

example : smallTree.vertices = [[], [1], [1, 1], [2]] ∧ smallTree.heights = [0, 1, 2, 1] := by
  simp [smallTree]

/-- The first visits are at the steps `0, 1, 2, 5`. -/
example : smallTree.vertices.map (smallTree.contourAddresses.idxOf ·) = [0, 1, 2, 5] := by
  simp [smallTree, List.idxOf_cons]

/-- They are the steps `2 * i - H_i`. -/
example : (List.range 4).map (fun i ↦ 2 * i - smallTree.heights.getD i 0) = [0, 1, 2, 5] := by
  simp [smallTree, List.range_succ]

/-- At the step `2 * i` with `i = 2` the contour is not `H_i`. -/
example : smallTree.contour.getD (2 * 2) 0 = 0 ∧ smallTree.heights.getD 2 0 = 2 := by
  simp [smallTree]

/-- The steps `3` and `5` have the same depth, but not the same vertex. -/
example : smallTree.contour.getD 3 0 = smallTree.contour.getD 5 0 ∧
    smallTree.contourAddresses.getD 3 [] ≠ smallTree.contourAddresses.getD 5 [] := by
  simp [smallTree]

/-- The most recent common ancestor of `[1, 1]` and `[2]` is the root. -/
example : IsLeast ((smallTree.contour.getD · 0) '' Set.Icc 2 5) 0 := by
  simpa [smallTree] using smallTree.isLeast_contour_commonAncestor (i := 2) (j := 3) (by simp)
    (by simp [smallTree])

/-- The bound on the contour between two consecutive first visits is attained. -/
example : |(smallTree.contour.getD 4 0 : ℤ) - smallTree.heights.getD 2 0| =
    |(smallTree.heights.getD (2 + 1) 0 : ℤ) - smallTree.heights.getD 2 0| + 1 := by
  simp [smallTree]

/-- For `i = 2` the two normalized clocks differ by `1 / 6`, and the bound is `(2 + 2) / 6`. -/
example : |((2 * 2 - smallTree.heights.getD 2 0 : ℕ) : ℝ) / (2 * (smallTree.size - 1)) -
      (2 : ℕ) / smallTree.size| =
    1 / 6 ∧ ((smallTree.height : ℝ) + 2) / (2 * (smallTree.size - 1)) = 4 / 6 := by
  norm_num [smallTree, abs_of_neg]

/-- The walk around the tree with one vertex has one visit. -/
example : (leaf ()).contourAddresses = [[]] ∧ (leaf ()).contour = [0] := by
  simp

/-- The contour of the mirror image is reversed. -/
example : smallTree.mirror.contour = [0, 1, 0, 1, 2, 1, 0] := by
  simp [smallTree]

/-- The heights of the mirror image are not reversed. -/
example : smallTree.mirror.heights = [0, 1, 1, 2] ∧ smallTree.heights.reverse = [1, 2, 1, 0] := by
  simp [smallTree]

/-- The first visits in the mirror image. -/
example : smallTree.mirror.vertices.map (smallTree.mirror.contourAddresses.idxOf ·) =
    [0, 1, 3, 4] := by
  simp [smallTree, List.idxOf_cons]

end TauCeti.Examples.DepthFirstWalk
