/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Free
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Control.Fold
public import Mathlib.Data.Fintype.Card

/-!
# Free additive magmas as binary trees

An element of `FreeAddMagma ι` is a binary tree with leaves labelled by `ι`, that is, a formal
non-associative sum. This file records the tree structure: the list of leaves from left to right,
which is the `Traversable.toList` of the tree, and the height, the largest number of additions on
a path from a leaf to the root. The exact evaluation `FreeAddMagma.lift x t` in a commutative
additive monoid is the sum of `x` over the leaves, so it is `∑ i, x i` when every index occurs
exactly once.

The left comb `leftComb n` and the complete binary tree `balanced r` are the summation orders of
recursive and pairwise summation.

## Main definitions

* `FreeAddMagma.height`: the length of the longest path from the root to a leaf.
* `FreeAddMagma.leftComb n`: the tree `((x₀ + x₁) + x₂) + ⋯ + xₙ` on `Fin (n + 1)`.
* `FreeAddMagma.balanced r`: the complete binary tree on `Fin (2 ^ r)`.

## Main results

* `FreeAddMagma.toList_add`: the leaves of `a + b` are those of `a` followed by those of `b`.
* `FreeAddMagma.height_lt_length`: a tree with `n` leaves has height at most `n - 1`.
* `FreeAddMagma.lift_eq_sum`: if every index occurs exactly once among the leaves, the exact
  evaluation is `∑ i, x i`.
* `FreeAddMagma.toList_leftComb`, `FreeAddMagma.height_leftComb`, `FreeAddMagma.toList_balanced`,
  `FreeAddMagma.height_balanced`: the leaves and heights of the two trees.
-/

public section

namespace FreeAddMagma

variable {ι κ : Type*}

/-! ### Leaves -/

/-- A single leaf. -/
@[simp]
theorem toList_of (i : ι) : Traversable.toList (of i) = [i] := rfl

/-- The leaves of `a + b` are those of `a` followed by those of `b`. -/
@[simp]
theorem toList_add (a b : FreeAddMagma ι) :
    Traversable.toList (a + b) = Traversable.toList a ++ Traversable.toList b := by
  -- `toList` is `foldMap FreeMonoid.of`, and `FreeAddMagma.traverse` folds the two subtrees
  -- from left to right, so the two folds are concatenated.
  simp only [Traversable.toList_spec]
  rfl

/-- Relabelling a tree relabels its leaves. Unlike `Traversable.toList_map`, the two label types
may live in different universes. -/
@[simp]
theorem toList_map (f : ι → κ) (t : FreeAddMagma ι) :
    Traversable.toList (map f t) = (Traversable.toList t).map f := by
  induction t with
  | ih1 i => rfl
  | ih2 a b ha hb => simp [ha, hb]

/-- The number of leaves is the length `FreeAddMagma.length`. -/
@[simp]
theorem length_toList (t : FreeAddMagma ι) : (Traversable.toList t).length = t.length := by
  induction t with
  | ih1 i => rfl
  | ih2 a b ha hb => simp [ha, hb]

/-- The exact evaluation of a tree in an additive monoid is the sum over its leaves, from left to
right. -/
theorem lift_eq_sum_toList {M : Type*} [AddMonoid M] (x : ι → M) (t : FreeAddMagma ι) :
    lift x t = ((Traversable.toList t).map x).sum := by
  induction t with
  | ih1 i => simp
  | ih2 a b ha hb => simp [ha, hb]

/-- If every index occurs exactly once among the leaves, the exact evaluation of the tree is the
sum `∑ i, x i`, whatever the shape of the tree. -/
theorem lift_eq_sum [Fintype ι] {M : Type*} [AddCommMonoid M] (x : ι → M)
    {t : FreeAddMagma ι} (hnd : (Traversable.toList t).Nodup)
    (hmem : ∀ i, i ∈ Traversable.toList t) : lift x t = ∑ i, x i := by
  classical
  rw [lift_eq_sum_toList, ← List.sum_toFinset x hnd]
  congr
  ext i
  simp [hmem]

/-- If every index occurs exactly once among the leaves, there are as many leaves as indices. -/
theorem length_eq_card [Fintype ι] {t : FreeAddMagma ι} (hnd : (Traversable.toList t).Nodup)
    (hmem : ∀ i, i ∈ Traversable.toList t) : t.length = Fintype.card ι := by
  classical
  rw [← length_toList, ← List.toFinset_card_of_nodup hnd, ← Finset.card_univ]
  congr
  ext i
  simp [hmem]

/-- The exact evaluation of a tree with nonnegative summands is nonnegative. -/
theorem lift_nonneg {M : Type*} [AddMonoid M] [Preorder M] [AddLeftMono M] {x : ι → M}
    (hx : ∀ i, 0 ≤ x i) (t : FreeAddMagma ι) : 0 ≤ lift x t := by
  induction t with
  | ih1 i => exact hx i
  | ih2 a b ha hb => simpa using add_nonneg ha hb

/-- The triangle inequality for the exact evaluation of a tree. -/
theorem abs_lift_le {M : Type*} [AddCommGroup M] [Lattice M] [AddLeftMono M] (x : ι → M)
    (t : FreeAddMagma ι) : |lift x t| ≤ lift (fun i ↦ |x i|) t := by
  induction t with
  | ih1 i => simp
  | ih2 a b ha hb => simpa using (abs_add_le _ _).trans (add_le_add ha hb)

/-! ### Height -/

/-- The height of a tree: the length of the longest path from the root to a leaf, which is the
largest number of additions an evaluation performs on the way from one summand to the result. -/
def height : FreeAddMagma ι → ℕ
  | of _ => 0
  | a + b => max a.height b.height + 1

/-- A leaf has height `0`. -/
@[simp]
theorem height_of (i : ι) : (of i).height = 0 := (rfl)

/-- The height of `a + b` is one more than the larger height of `a` and `b`. -/
@[simp]
theorem height_add (a b : FreeAddMagma ι) : (a + b).height = max a.height b.height + 1 := (rfl)

/-- A tree with `n` leaves has height at most `n - 1`. -/
theorem height_lt_length (t : FreeAddMagma ι) : t.height < t.length := by
  induction t with
  | ih1 i => simp
  | ih2 a b ha hb =>
    have := a.length_pos
    have := b.length_pos
    simp only [height_add, length]
    omega

/-! ### Recursive and pairwise summation orders -/

/-- The left comb `((x₀ + x₁) + x₂) + ⋯ + xₙ`, the order of recursive summation. -/
def leftComb : (n : ℕ) → FreeAddMagma (Fin (n + 1))
  | 0 => of 0
  | n + 1 => map Fin.castSucc (leftComb n) + of (Fin.last (n + 1))

/-- The complete binary tree on `2 ^ r` leaves, the order of pairwise summation: the two halves
are summed recursively and their sums added. -/
def balanced : (r : ℕ) → FreeAddMagma (Fin (2 ^ r))
  | 0 => of 0
  | r + 1 =>
    map (Fin.cast (Nat.two_pow_succ r).symm ∘ Fin.castAdd (2 ^ r)) (balanced r) +
      map (Fin.cast (Nat.two_pow_succ r).symm ∘ Fin.natAdd (2 ^ r)) (balanced r)

/-- Relabelling the leaves does not change the height. -/
@[simp]
theorem height_map (f : ι → κ) (t : FreeAddMagma ι) : (map f t).height = t.height := by
  induction t with
  | ih1 i => rfl
  | ih2 a b ha hb => simp [ha, hb]

/-- The leaves of the left comb are `0, …, n` in order. -/
@[simp]
theorem toList_leftComb (n : ℕ) : Traversable.toList (leftComb n) = List.finRange (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [leftComb, ih, List.finRange_succ_last (n := n + 1)]

/-- The left comb on `n + 1` leaves has height `n`. -/
@[simp]
theorem height_leftComb (n : ℕ) : (leftComb n).height = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [leftComb, ih]

/-- The leaves of the complete binary tree are `0, …, 2 ^ r - 1` in order. -/
@[simp]
theorem toList_balanced (r : ℕ) : Traversable.toList (balanced r) = List.finRange (2 ^ r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [balanced, toList_add, toList_map, ih]
    apply List.ext_getElem
    · simp [Nat.two_pow_succ]
    · intro i h₁ h₂
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_append, List.length_map,
        List.length_finRange, Function.comp_apply]
      split <;> simp [Fin.ext_iff]
      omega

/-- The complete binary tree on `2 ^ r` leaves has height `r`. -/
@[simp]
theorem height_balanced (r : ℕ) : (balanced r).height = r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [balanced, ih]

end FreeAddMagma
