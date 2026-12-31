/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.STree.Binary
public import TauCeti.Combinatorics.Tree.Plane.STree.FussCatalan
public import TauCeti.Combinatorics.Tree.Plane.STree.Path

/-!
# Examples of encodings of plane `S`-trees

The two plane `{2}`-trees with `5` vertices and `3` leaves have the words `[2, 2, 0, 0, 0]` and
`[2, 0, 2, 0, 0]`. This file computes their step sequences, their paths below the diagonal, which
end at `(2, 2)`, and their bracketings `((xx)x)` and `(x(xx))`. They are also the plane trees of the
two binary trees with `2` internal nodes. There are `catalan 3 = 5` plane `{2}`-trees with `7`
vertices and `4` leaves.

For one outdegree `3`, the plane `{3}`-trees with `j = 2` and `j = 3` internal vertices number
`fussCatalan 3 2 = 3` and `fussCatalan 3 3 = 12`, and there is no plane `{3}`-tree with `5`
vertices. For one outdegree `1` there is one tree, a path, with each number of vertices.

The other examples are boundary cases: a leaf is an `S`-tree for every `S`, also if `0 ∉ S`; the
step `(0, 0)` occurs if `1 ∈ S`; `()` is not a bracketing, even if `0 ∈ S`; and there is no plane
tree without vertices, although `x` has as many letters `(` as the truncated difference `0 - 1`.
-/

public section

namespace TauCeti.Examples.STree

open PlaneTree BracketLetter

/-- The tree whose root has two children, the first of which has two children. -/
def leftTree : PlaneTree Unit := node () [node () [leaf (), leaf ()], leaf ()]

/-- The tree whose root has two children, the second of which has two children. -/
def rightTree : PlaneTree Unit := node () [leaf (), node () [leaf (), leaf ()]]

example : leftTree ∈ sTrees {2} 5 3 ∧ rightTree ∈ sTrees {2} 5 3 := by
  simp [leftTree, rightTree, leafCount_def]

example : leftTree.degrees = [2, 2, 0, 0, 0] ∧ rightTree.degrees = [2, 0, 2, 0, 0] := by
  simp [leftTree, rightTree]

/-- The step sequences, with partial sums `1, 2, 1, 0` and `1, 0, 1, 0`. -/
example : leftTree.degrees.treeCodeToSteps = [1, 1, -1, -1] ∧
    rightTree.degrees.treeCodeToSteps = [1, -1, 1, -1] := by
  simp [leftTree, rightTree, List.treeCodeToSteps_def]

/-- The paths below the diagonal, from `(0, 0)` to `(2, 2)`. -/
example : leftTree.degrees.treeCodeToDiagPath = [(1, 0), (1, 0), (0, 1), (0, 1)] ∧
    rightTree.degrees.treeCodeToDiagPath = [(1, 0), (0, 1), (1, 0), (0, 1)] := by
  simp [leftTree, rightTree, List.treeCodeToDiagPath_def]

/-- The bracketings `((xx)x)` and `(x(xx))`. -/
example : leftTree.bracketing = [lp, lp, x, x, rp, x, rp] ∧
    rightTree.bracketing = [lp, x, lp, x, x, rp, rp] := by
  simp [leftTree, rightTree]

/-- The two binary trees with `2` internal nodes give the two plane `{2}`-trees with `5`
vertices. -/
example : (BinaryTree.node () (.node () .nil .nil) .nil).toPlaneTree = leftTree ∧
    (BinaryTree.node () .nil (.node () .nil .nil)).toPlaneTree = rightTree := by
  simp [leftTree, rightTree]

/-- There are `catalan 3 = 5` plane `{2}`-trees with `7` vertices and `4` leaves. -/
example : (sTrees {2} 7 4).ncard = 5 := by
  rw [ncard_sTrees_two 3, catalan_three]

/-- The three plane `{3}`-trees with two internal vertices have `7` vertices and `5` leaves. -/
example : (sTrees {3} 7 5).ncard = 3 := by
  rw [ncard_sTrees_singleton (k := 3) three_ne_zero 2, Nat.fussCatalan_def]
  decide

/-- There are `12` plane `{3}`-trees with three internal vertices. -/
example : (sTrees {3} 10 7).ncard = 12 := by
  rw [ncard_sTrees_singleton (k := 3) three_ne_zero 3, Nat.fussCatalan_def]
  decide

/-- There is no plane `{3}`-tree with `5` vertices. -/
example (m : ℕ) : sTrees {3} 5 m = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty, sTrees_singleton_nonempty_iff]
  omega

/-- The plane `{1}`-trees are the paths: there is one with each number of vertices. -/
example (j : ℕ) : (sTrees {1} (j + 1) 1).ncard = 1 := by
  simpa [Nat.fussCatalan_one_left] using ncard_sTrees_singleton (k := 1) one_ne_zero j

/-- A leaf is always allowed: it is a `{2}`-tree. -/
example : (leaf ()).IsSTree {2} := by
  simp

/-- The word `[0, 2, 0]` has length `3`, two letters `0` and its other letter in `{2}`, but it is
not the word of a tree. -/
example : [0, 2, 0] ∉ sCodes {2} 3 2 := by
  intro h
  simpa using (List.isForestCode_cons_succ_iff (r := 0)).1 (mem_sCodes_iff.1 h).1

/-- The path with one step `(0, 0)` and the empty path belong to different trees. -/
example : [1, 0].treeCodeToDiagPath = [(0, 0)] ∧ [0].treeCodeToDiagPath = [] := by
  simp [List.treeCodeToDiagPath_def]

/-- The word `()` is never an `S`-bracketing, even if `0 ∈ S`. -/
example (S : Set ℕ) : ¬IsSBracketing S [lp, rp] := by
  intro h
  obtain ⟨t, -, ht⟩ := isSBracketing_iff_exists.1 h
  have := t.leafCount_pos
  rw [← count_x_bracketing, ht] at this
  exact absurd this (by decide)

/-- The word `(x)` is a `{1}`-bracketing. -/
example : IsSBracketing {1} [lp, x, rp] :=
  .wrap [[x]] (by simp) (by simp) (by simpa using .letter)

/-- There is no tree with `0` vertices and one leaf. The word `x` has no letter `(`, which is the
truncated difference `0 - 1`, so the count of the letters `(` has to be stated as a sum. -/
example : sTrees {2} 0 1 = ∅ ∧ [x].count lp = 0 - 1 ∧ [x].count lp + 1 ≠ 0 := by
  refine ⟨Set.not_nonempty_iff_eq_empty.1 fun h ↦ ?_, by decide, by decide⟩
  simpa using mem_Icc_of_sTrees_nonempty h

end TauCeti.Examples.STree
