/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.DyckWord
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Examples of Dyck words of plane trees

The tree `smallTree`, whose root has two children, the first of which has one child, has the steps
`U U D D U D`. Its contour `[0, 1, 2, 1, 0, 1, 0]` is the walk with these steps, and the
first-return decomposition of the word gives the tree back.

The steps of a forest are those of the tree obtained by adding a root below its trees, so they are
not the steps of the forest contour: the forest of two one-vertex trees has steps `U D U D` and
contour `[0, 0]`. That contour has one step from `0` to `0`, where it splits into the contours of
the two trees. The contour `[0, 1, 0]` has no such step and is that of a forest of one tree.

The contours of the trees with three vertices are the nonnegative walks of length `4` with steps
`1` and `-1` from `0` to `0`. The alternating walk `0, 1, 0, 1, 0` is one of them. The constant walk
`0, 0, 0` is not a contour.

The Dyck word forgets the labels, so the bijection needs a type with only one label. Counting Dyck
words then counts plane trees.
-/

public section

namespace TauCeti.Examples.PlaneTreeDyckWord

open DyckStep PlaneTree

/-- The tree whose root has two children, the first of which has one child. -/
def smallTree : PlaneTree Unit := node () [node () [leaf ()], leaf ()]

example : smallTree.dyckSteps = [U, U, D, D, U, D] := by
  simp [smallTree]

/-- The word of `smallTree` has semilength `3`, its number of edges. -/
example : smallTree.toDyckWord.semilength = 3 ∧ smallTree.size = 3 + 1 := by
  simp [smallTree]

/-- After the three steps `U U D`, the contour is at height `2 - 1 = 1`. -/
example : smallTree.contour.getD 3 0 = 1 := by
  have h := smallTree.contour_getD_add_count_D 3
  have hsteps : smallTree.dyckSteps.take 3 = [U, U, D] := by simp [smallTree]
  simp only [hsteps, List.count_cons, List.count_nil] at h
  simpa using h

/-- The word `U U D D U D` is `U p D q` with `p` and `q` both equal to `U D`. Its tree is
`smallTree`. -/
example : PlaneTree.equivDyckWord.symm ((DyckWord.nest 0).nest + DyckWord.nest 0) = smallTree := by
  simp [smallTree, leaf_def]

/-- The walk `0, 1, 0, 1, 0` is the contour of a tree with three vertices. -/
example : ∃ t : PlaneTree Unit, t.size = 3 ∧ ∀ k ≤ 4, (t.contour.getD k 0 : ℤ) = (k % 2 : ℕ) :=
  (exists_contour_getD_eq_iff (n := 2) (S := fun k ↦ (k % 2 : ℕ))).2 (by decide)

/-- The constant walk `0, 0, 0` is not the contour of a tree with two vertices. -/
example : ¬ ∃ t : PlaneTree Unit, t.size = 2 ∧ ∀ k ≤ 2, (t.contour.getD k 0 : ℤ) = 0 := fun h ↦ by
  simpa using ((exists_contour_getD_eq_iff (n := 1) (S := 0)).1 h).2.1 0

/-- A tree with one vertex has no steps. -/
example : (leaf ()).dyckSteps = [] ∧ (leaf ()).toDyckWord = 0 := by
  simp

/-- The steps of a forest are not those of its contour. -/
example : PlaneForest.dyckSteps [leaf (), leaf ()] = [U, D, U, D] ∧
    PlaneForest.contour [leaf (), leaf ()] = [0, 0] := by
  simp

/-- The contour `[0, 0]` splits at its step from `0` to `0`. -/
example : [0, 0].splitBy (· != ·) = [[0], [0]] := by
  simpa using PlaneForest.splitBy_contour [leaf (), leaf ()]

/-- The contour `[0, 1, 0]` does not split. -/
example : [0, 1, 0].splitBy (· != ·) = [[0, 1, 0]] := by
  simpa using PlaneForest.splitBy_contour [node () [leaf ()]]

/-- Two trees with different labels can have the same Dyck word. -/
example : (leaf true).toDyckWord = (leaf false).toDyckWord ∧ leaf true ≠ leaf false := by
  simp [leaf_def]

/-- One equivalence gives the steps, the semilength and the contour heights, read in `ℤ`. -/
example : ∃ e : PlaneTree Unit ≃ DyckWord, ∀ t : PlaneTree Unit,
    (e t).toList = t.dyckSteps ∧ (e t).semilength + 1 = t.size ∧
      ∀ i : ℕ, (t.contour.getD i 0 : ℤ) =
        ((t.dyckSteps.take i).count U : ℤ) - (t.dyckSteps.take i).count D :=
  ⟨equivDyckWord, fun t ↦ ⟨by simp, by simp, fun i ↦ by
    have := t.contour_getD_add_count_D i
    omega⟩⟩

/-- There are `catalan n` plane trees with `n` edges, since there are `catalan n` Dyck words of
semilength `n`. -/
example (n : ℕ) : Nat.card {t : PlaneTree Unit // t.size = n + 1} = catalan n := by
  rw [← DyckWord.card_dyckWord_semilength_eq_catalan, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr <| equivDyckWord.subtypeEquiv fun t ↦ by
    rw [← t.semilength_toDyckWord_add_one, equivDyckWord_apply, Nat.add_right_cancel_iff]

end TauCeti.Examples.PlaneTreeDyckWord
