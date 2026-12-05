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
# Free magmas as binary trees

An element of `FreeMagma ι` is a binary tree with leaves labelled by `ι`, that is, a formal
non-associative product, and an element of `FreeAddMagma ι` is a formal non-associative sum.
This file records the tree structure: the list of leaves from left to right, which is the
`Traversable.toList` of the tree, and the height, the largest number of operations on a path from
a leaf to the root. The exact evaluation `FreeMagma.lift x t` in a commutative monoid is the
product of `x` over the leaves, so it is `∏ i, x i` when every index occurs exactly once. The
additive versions are generated with `to_additive`.

The left comb `FreeAddMagma.leftComb n` and the complete binary tree `FreeAddMagma.balanced r` are
the summation orders of recursive and pairwise summation.

## Main definitions

* `FreeMagma.height`, `FreeAddMagma.height`: the length of the longest path from the root to a
  leaf.
* `FreeAddMagma.leftComb n`: the tree `((x₀ + x₁) + x₂) + ⋯ + xₙ` on `Fin (n + 1)`.
* `FreeAddMagma.balanced r`: the complete binary tree on `Fin (2 ^ r)`.

## Main results

* `FreeMagma.toList_mul`, `FreeAddMagma.toList_add`: the leaves of `a * b` are those of `a`
  followed by those of `b`.
* `FreeMagma.height_lt_length`: a tree with `n` leaves has height at most `n - 1`.
* `FreeMagma.lift_eq_prod`, `FreeAddMagma.lift_eq_sum`: if every index occurs exactly once among
  the leaves, the exact evaluation is `∏ i, x i`, respectively `∑ i, x i`.
* `FreeAddMagma.toList_leftComb`, `FreeAddMagma.height_leftComb`,
  `FreeAddMagma.toList_balanced`, `FreeAddMagma.height_balanced`: the leaves and heights of the
  two trees.
-/

public section

namespace FreeMagma

universe u

variable {ι κ : Type*}

/-! ### Leaves -/

/-- A single leaf. -/
@[to_additive (attr := simp) /-- A single leaf. -/]
theorem toList_of (i : ι) : Traversable.toList (of i) = [i] := rfl

/-- Folding `a * b` multiplies the folds of `a` and of `b`: `traverse` combines the two subtrees
with `<*>`, which in the applicative `Const ω` is multiplication in `ω`. -/
private theorem foldMap_mul {α ω : Type u} [One ω] [Mul ω] (f : α → ω) (a b : FreeMagma α) :
    Traversable.foldMap f (a * b) = Traversable.foldMap f a * Traversable.foldMap f b :=
  rfl

/-- Folding `a + b` multiplies the folds of `a` and of `b`: `traverse` combines the two subtrees
with `<*>`, which in the applicative `Const ω` is multiplication in `ω`. -/
private theorem _root_.FreeAddMagma.foldMap_add {α ω : Type u} [One ω] [Mul ω] (f : α → ω)
    (a b : FreeAddMagma α) :
    Traversable.foldMap f (a + b) = Traversable.foldMap f a * Traversable.foldMap f b :=
  rfl

/-- The leaves of `a + b` are those of `a` followed by those of `b`. -/
@[simp]
theorem _root_.FreeAddMagma.toList_add (a b : FreeAddMagma ι) :
    Traversable.toList (a + b) = Traversable.toList a ++ Traversable.toList b := by
  simp only [Traversable.toList_spec, FreeAddMagma.foldMap_add, FreeMonoid.toList_mul]

/-- The leaves of `a * b` are those of `a` followed by those of `b`. -/
@[to_additive existing, simp]
theorem toList_mul (a b : FreeMagma ι) :
    Traversable.toList (a * b) = Traversable.toList a ++ Traversable.toList b := by
  -- Proved apart from `FreeAddMagma.toList_add`: `to_additive` would turn the `FreeMonoid` of
  -- `toList` in this proof into `FreeAddMonoid`.
  simp only [Traversable.toList_spec, foldMap_mul, FreeMonoid.toList_mul]

/-- Relabelling a tree relabels its leaves. Unlike `Traversable.toList_map`, the two label types
may live in different universes. -/
@[to_additive (attr := simp) /-- Relabelling a tree relabels its leaves. Unlike
`Traversable.toList_map`, the two label types may live in different universes. -/]
theorem toList_map (f : ι → κ) (t : FreeMagma ι) :
    Traversable.toList (map f t) = (Traversable.toList t).map f := by
  induction t with
  | ih1 i => rfl
  | ih2 a b ha hb => simp [ha, hb]

/-- The number of leaves is the length `FreeMagma.length`. -/
@[to_additive (attr := simp) /-- The number of leaves is the length `FreeAddMagma.length`. -/]
theorem length_toList (t : FreeMagma ι) : (Traversable.toList t).length = t.length := by
  induction t with
  | ih1 i => rfl
  | ih2 a b ha hb => simp [ha, hb]

/-- The exact evaluation of a tree in a monoid is the product over its leaves, from left to
right. -/
@[to_additive /-- The exact evaluation of a tree in an additive monoid is the sum over its leaves,
from left to right. -/]
theorem lift_eq_prod_toList {M : Type*} [Monoid M] (x : ι → M) (t : FreeMagma ι) :
    lift x t = ((Traversable.toList t).map x).prod := by
  induction t with
  | ih1 i => simp
  | ih2 a b ha hb => simp [ha, hb]

/-- If every index occurs exactly once among the leaves, the exact evaluation of the tree is the
product `∏ i, x i`, whatever the shape of the tree. -/
@[to_additive /-- If every index occurs exactly once among the leaves, the exact evaluation of the
tree is the sum `∑ i, x i`, whatever the shape of the tree. -/]
theorem lift_eq_prod [Fintype ι] {M : Type*} [CommMonoid M] (x : ι → M)
    {t : FreeMagma ι} (hnd : (Traversable.toList t).Nodup)
    (hmem : ∀ i, i ∈ Traversable.toList t) : lift x t = ∏ i, x i := by
  classical
  rw [lift_eq_prod_toList, ← List.prod_toFinset x hnd]
  congr
  ext i
  simp [hmem]

/-- If every index occurs exactly once among the leaves, there are as many leaves as indices. -/
@[to_additive /-- If every index occurs exactly once among the leaves, there are as many leaves
as indices. -/]
theorem length_eq_card [Fintype ι] {t : FreeMagma ι} (hnd : (Traversable.toList t).Nodup)
    (hmem : ∀ i, i ∈ Traversable.toList t) : t.length = Fintype.card ι := by
  classical
  rw [← length_toList, ← List.toFinset_card_of_nodup hnd, ← Finset.card_univ]
  congr
  ext i
  simp [hmem]

/-- The exact evaluation of a tree with factors at least `1` is at least `1`. -/
@[to_additive lift_nonneg /-- The exact evaluation of a tree with nonnegative summands is
nonnegative. -/]
theorem one_le_lift {M : Type*} [Monoid M] [Preorder M] [MulLeftMono M] {x : ι → M}
    (hx : ∀ i, 1 ≤ x i) (t : FreeMagma ι) : 1 ≤ lift x t := by
  induction t with
  | ih1 i => exact hx i
  | ih2 a b ha hb => simpa using one_le_mul ha hb

/-- The triangle inequality for the exact evaluation of a tree. -/
@[to_additive /-- The triangle inequality for the exact evaluation of a tree. -/]
theorem mabs_lift_le {M : Type*} [CommGroup M] [Lattice M] [MulLeftMono M] (x : ι → M)
    (t : FreeMagma ι) : |lift x t|ₘ ≤ lift (fun i ↦ |x i|ₘ) t := by
  induction t with
  | ih1 i => simp
  | ih2 a b ha hb => simpa using (mabs_mul_le _ _).trans (mul_le_mul' ha hb)

/-! ### Height -/

/-- The height of a tree: the length of the longest path from the root to a leaf, which is the
largest number of multiplications an evaluation performs on the way from one factor to the
result. -/
def height : FreeMagma ι → ℕ
  | of _ => 0
  | a * b => max a.height b.height + 1

end FreeMagma

/-- The height of a tree: the length of the longest path from the root to a leaf, which is the
largest number of additions an evaluation performs on the way from one summand to the result. -/
def FreeAddMagma.height {ι : Type*} : FreeAddMagma ι → ℕ
  | of _ => 0
  | a + b => max a.height b.height + 1

attribute [to_additive existing] FreeMagma.height

namespace FreeMagma

variable {ι κ : Type*}

/-- A leaf has height `0`. -/
@[to_additive (attr := simp) /-- A leaf has height `0`. -/]
theorem height_of (i : ι) : (of i).height = 0 := (rfl)

/-- The height of `a * b` is one more than the larger height of `a` and `b`. -/
@[to_additive (attr := simp) /-- The height of `a + b` is one more than the larger height of `a`
and `b`. -/]
theorem height_mul (a b : FreeMagma ι) : (a * b).height = max a.height b.height + 1 := (rfl)

/-- A tree with `n` leaves has height at most `n - 1`. -/
@[to_additive /-- A tree with `n` leaves has height at most `n - 1`. -/]
theorem height_lt_length (t : FreeMagma ι) : t.height < t.length := by
  induction t with
  | ih1 i => simp
  | ih2 a b ha hb =>
    have := a.length_pos
    have := b.length_pos
    simp only [height_mul, length]
    omega

/-- Relabelling the leaves does not change the height. -/
@[to_additive (attr := simp) /-- Relabelling the leaves does not change the height. -/]
theorem height_map (f : ι → κ) (t : FreeMagma ι) : (map f t).height = t.height := by
  induction t with
  | ih1 i => rfl
  | ih2 a b ha hb => simp [ha, hb]

end FreeMagma

namespace FreeAddMagma

variable {ι : Type*}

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

/-- The left comb on one leaf is that leaf. -/
theorem leftComb_zero : leftComb 0 = of 0 := (rfl)

/-- The left comb on `n + 2` leaves adds the last leaf to the left comb on the first `n + 1`. -/
theorem leftComb_succ (n : ℕ) :
    leftComb (n + 1) = map Fin.castSucc (leftComb n) + of (Fin.last (n + 1)) := (rfl)

/-- The complete binary tree on one leaf is that leaf. -/
theorem balanced_zero : balanced 0 = of 0 := (rfl)

/-- The complete binary tree on `2 ^ (r + 1)` leaves is the sum of two copies of the complete
binary tree on `2 ^ r` leaves, on the first and the second half of the indices. -/
theorem balanced_succ (r : ℕ) :
    balanced (r + 1) =
      map (Fin.cast (Nat.two_pow_succ r).symm ∘ Fin.castAdd (2 ^ r)) (balanced r) +
        map (Fin.cast (Nat.two_pow_succ r).symm ∘ Fin.natAdd (2 ^ r)) (balanced r) := (rfl)

/-- The leaves of the left comb are `0, …, n` in order. -/
@[simp]
theorem toList_leftComb (n : ℕ) : Traversable.toList (leftComb n) = List.finRange (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [leftComb_succ, ih, List.finRange_succ_last (n := n + 1)]

/-- The left comb on `n + 1` leaves has height `n`. -/
@[simp]
theorem height_leftComb (n : ℕ) : (leftComb n).height = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [leftComb_succ, ih]

/-- The leaves of the complete binary tree are `0, …, 2 ^ r - 1` in order. -/
@[simp]
theorem toList_balanced (r : ℕ) : Traversable.toList (balanced r) = List.finRange (2 ^ r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [balanced_succ, toList_add, toList_map, ih]
    apply List.ext_getElem
    · simp [Nat.two_pow_succ]
    · intro i h₁ h₂
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_append, List.length_map,
        List.length_finRange, Function.comp_apply]
      split
      · simp
      · simp [Fin.ext_iff]
        omega

/-- The complete binary tree on `2 ^ r` leaves has height `r`. -/
@[simp]
theorem height_balanced (r : ℕ) : (balanced r).height = r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [balanced_succ, ih]

end FreeAddMagma
