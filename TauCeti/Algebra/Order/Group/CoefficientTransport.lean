/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Algebra.Order.Group.Unbundled.Basic
public import Mathlib.Algebra.Order.Interval.Set.Monoid
public import Mathlib.Data.Set.Function
public import TauCeti.Algebra.Group.Surjective

/-!
# Support and agreement of group-indexed coefficients under translation

For a surjective component map `e : κ → ι`, translate each coefficient sequence by `q j`:
`n ↦ c (e j) (n + q j)`. A lower support bound `L i` becomes `L (e j) - q j`, and agreement on
`[L i, B i]` becomes agreement on `[L (e j) - q j, B (e j) - q j]`.

The indices lie in a partially ordered additive commutative group whose order is preserved by
translation.

## Main results

* `Function.Surjective.forall_eq_zero_of_lt_apply_add_iff`: vanishing below a componentwise
  bound is equivalent to vanishing below the translated bound after surjective reindexing.
* `Function.Surjective.forall_eqOn_Icc_comp_add_right_iff`: agreement on componentwise closed
  intervals is equivalent to agreement on their translations after surjective reindexing.
-/

public section

namespace Function.Surjective

/-- A lower support bound for coefficients indexed by a partially ordered additive commutative
group transports through a surjective component map and a componentwise translation. -/
theorem forall_eq_zero_of_lt_apply_add_iff {κ ι α G : Type*} [AddCommGroup G] [PartialOrder G]
    [IsOrderedAddMonoid G] [Zero α] {e : κ → ι} (he : Surjective e)
    (q : κ → G) (c : ι → G → α) (L : ι → G) :
    (∀ j n, n < L (e j) - q j → c (e j) (n + q j) = 0) ↔
      ∀ i n, n < L i → c i n = 0 := by
  rw [← he.forall_apply_add_iff q fun i m ↦ m < L i → c i m = 0]
  simp only [lt_sub_iff_add_lt]

/-- Agreement on componentwise closed intervals for coefficients indexed by a partially ordered
additive commutative group transports through a surjective component map and translation. -/
theorem forall_eqOn_Icc_comp_add_right_iff {κ ι α G : Type*} [AddCommGroup G] [PartialOrder G]
    [IsOrderedAddMonoid G] {e : κ → ι} (he : Surjective e)
    (q : κ → G) (c d : ι → G → α) (L B : ι → G) :
    (∀ j, Set.EqOn (c (e j) ∘ fun n ↦ n + q j) (d (e j) ∘ fun n ↦ n + q j)
        (Set.Icc (L (e j) - q j) (B (e j) - q j))) ↔
      ∀ i, Set.EqOn (c i) (d i) (Set.Icc (L i) (B i)) := by
  simp only [Set.eqOn_comp_right_iff, Set.image_add_const_Icc, sub_add_cancel]
  exact (he.forall (p := fun i ↦ Set.EqOn (c i) (d i) (Set.Icc (L i) (B i)))).symm

end Function.Surjective
