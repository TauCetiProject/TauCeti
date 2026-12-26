/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.DegreeSeries
import TauCeti.Combinatorics.Tree.Plane.Enumeration

/-!
# Examples of plane trees with prescribed numbers of children

With every number of children allowed, the trees are counted by the Catalan numbers. With at most
two children they are counted by the Motzkin numbers, of which the fourth, `4`, comes from the `16`
words of length `4` with letters `0, 1, 2` and sum `3`. If `0` is not allowed, there are no trees.

The count of forests by words is a statement about sums `∑ w + k = n`, not about `∑ w = n - k`
with truncated subtraction: if `0 ∈ D`, then for `k > n` the word of zeros has sum `0 = n - k`, and
there is no forest.
-/

public section

namespace TauCeti.Examples.PlaneTreeDegreeSeries

/-- With no condition on the numbers of children, the trees are counted by Catalan numbers. -/
example (n : ℕ) : Nat.card (degreeTrees Set.univ (n + 1)) = catalan n := by
  refine Eq.trans ?_ (PlaneTree.card_planeTree_size (n := n + 1) (by omega))
  exact Nat.card_congr (.subtypeEquivRight fun t ↦ by simp)

/-- The number of words of length `n` with letters below `m` whose sum plus `k` is `n`, as a number
of functions between finite types. -/
theorem card_word_Iio (m n k : ℕ) :
    Nat.card {w : Fin n → ℕ // (∀ i, w i ∈ Set.Iio m) ∧ ∑ i, w i + k = n} =
      Fintype.card {w : Fin n → Fin m // ∑ i, (w i : ℕ) + k = n} := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun w := ⟨fun i ↦ ⟨w.val i, w.property.1 i⟩, w.property.2⟩
      invFun w := ⟨fun i ↦ w.val i, fun i ↦ (w.val i).isLt, w.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }

/-- There are four trees with four vertices, each with at most two children. -/
example : Nat.card (degreeTrees (Set.Iio 3) 4) = 4 := by
  have h := mul_card_degreeTrees (Set.Iio 3) 4
  rw [card_word_Iio, show Fintype.card {w : Fin 4 → Fin 3 // ∑ i, (w i : ℕ) + 1 = 4} = 16 by
    decide] at h
  omega

/-- There are two forests of two trees with three vertices, each with at most one child: a leaf and
an edge, in either order. -/
example : Nat.card (degreeForests (Set.Iio 2) 2 3) = 2 := by
  have h := mul_card_degreeForests (Set.Iio 2) 2 3
  rw [card_word_Iio, show Fintype.card {w : Fin 3 → Fin 2 // ∑ i, (w i : ℕ) + 2 = 3} = 3 by
    decide] at h
  omega

/-- A finite tree has a leaf, so no tree has two children at every vertex. -/
example (R : Type*) [Semiring R] : degreeTreeSeries R {2} = 0 := by
  ext n
  simp [degreeTrees_eq_empty_of_zero_notMem (D := {2}) (by simp) n]

/-- There is no forest of three trees with two vertices, while the word `0, 0` has sum `2 - 3`
in truncated subtraction. -/
example : degreeForests {0} 3 2 = ∅ ∧
    (fun _ ↦ 0 : Fin 2 → ℕ) ∈ {w | (∀ i, w i ∈ ({0} : Set ℕ)) ∧ ∑ i, w i = 2 - 3} := by
  simp [degreeForests_eq_empty_of_lt]

/-- For `k = 0` there may be words but no forest: the word `1` has length and sum `1`. -/
example : degreeForests {1} 0 1 = ∅ ∧
    (fun _ ↦ 1 : Fin 1 → ℕ) ∈ {w | (∀ i, w i ∈ ({1} : Set ℕ)) ∧ ∑ i, w i + 0 = 1} := by
  simp [degreeForests_zero_left]

end TauCeti.Examples.PlaneTreeDegreeSeries
