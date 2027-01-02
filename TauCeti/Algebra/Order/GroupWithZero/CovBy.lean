/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Order.Interval.Finset.Basic

/-!
# Cross-multiplied inequalities along a locally finite order

For positive functions `f` and `g` from a locally finite order to an ordered field, the quotient
`g / f` is strictly increasing as soon as it increases from each element to the elements covering
it. This file states this without division, as `g i * f j < f i * g j` for `i < j`, for nonnegative
functions with values in an ordered commutative monoid with zero.

For a function `A` of two variables the same holds in both variables at once: the inequality
`A i j' * A i' j < A i j * A i' j'` for all `i < i'` and `j < j'` follows from the case where `i'`
covers `i` and `j'` covers `j`. For a positive `A` on two linear orders this is *strict total
positivity of order two*, also known as strict log-supermodularity, and it is thus a condition on
adjacent indices.

## Main results

* `TauCeti.forall_mul_lt_mul_iff_forall_covBy`: the statement for two functions of one variable.
* `TauCeti.forall_mul_lt_mul_iff_forall_covBy₂`: the statement for a function of two variables.
-/

public section

namespace TauCeti

variable {ι R : Type*} [Preorder ι] [LocallyFiniteOrder ι] [CommMonoidWithZero R] [PartialOrder R]
  [PosMulStrictMono R] [PosMulReflectLT R]

/-- For nonnegative `f` and `g` on a locally finite order, `g i * f j < f i * g j` holds for all
`i < j` if it holds whenever `j` covers `i`. For positive `f` with values in an ordered field, the
inequality says that `g / f` is strictly increasing. -/
theorem forall_mul_lt_mul_iff_forall_covBy {f g : ι → R} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    (∀ ⦃i j⦄, i < j → g i * f j < f i * g j) ↔ ∀ ⦃i j⦄, i ⋖ j → g i * f j < f i * g j := by
  refine ⟨fun h i j hij ↦ h hij.lt, fun h i j hij ↦ ?_⟩
  rw [lt_iff_transGen_covBy] at hij
  induction hij with
  | single hij => exact h hij
  | @tail j k _ hjk ih =>
    have : MulPosMono R := PosMulMono.toMulPosMono
    refine lt_of_mul_lt_mul_left ?_ (mul_nonneg (hf j) (hg j))
    calc f j * g j * (g i * f k) = g i * f j * (g j * f k) := by ac_rfl
      _ < f i * g j * (f j * g k) :=
        mul_lt_mul_of_nonneg ih (h hjk) (mul_nonneg (hg i) (hf j)) (mul_nonneg (hg j) (hf k))
      _ = f j * g j * (f i * g k) := by ac_rfl

/-- For a nonnegative function `A` of two variables in locally finite orders,
`A i j' * A i' j < A i j * A i' j'` holds for all `i < i'` and `j < j'` if it holds whenever `i'`
covers `i` and `j'` covers `j`. -/
theorem forall_mul_lt_mul_iff_forall_covBy₂ {κ : Type*} [Preorder κ] [LocallyFiniteOrder κ]
    {A : ι → κ → R} (hA : ∀ i j, 0 ≤ A i j) :
    (∀ ⦃i i'⦄, i < i' → ∀ ⦃j j'⦄, j < j' → A i j' * A i' j < A i j * A i' j') ↔
      ∀ ⦃i i'⦄, i ⋖ i' → ∀ ⦃j j'⦄, j ⋖ j' → A i j' * A i' j < A i j * A i' j' := by
  refine ⟨fun h i i' hi j j' hj ↦ h hi.lt hj.lt, fun h i i' hi j j' hj ↦ ?_⟩
  -- First extend the inequality in the rows, then in the columns.
  rw [mul_comm (A i j')]
  refine (forall_mul_lt_mul_iff_forall_covBy (hA i) (hA i')).2 (fun j j' hj ↦ ?_) hj
  rw [mul_comm (A i' j)]
  exact (forall_mul_lt_mul_iff_forall_covBy (hA · j) (hA · j')).2 (fun i i' hi ↦ h hi hj) hi

end TauCeti
