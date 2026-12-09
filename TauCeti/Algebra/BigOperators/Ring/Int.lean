/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Finite sums of integer units

A finite sum of integer units over a finset is the number of terms equal to `1` minus the number of
terms equal to `-1` (`Int.sum_units_eq_card_filter_sub_card_filter`), and equally the cardinality of
the finset minus twice the number of terms equal to `-1`
(`Int.sum_units_eq_card_sub_two_mul_card_filter`). Over a finite type, the `finsum` form expresses
this as the difference of set cardinalities (`Int.finsum_units_eq_ncard_sub_ncard`).
-/

public section

namespace Int

/-- The sum of a family of integer units over a finset is the number of indices in the finset at
which it is `1` minus the number of indices at which it is `-1`. -/
theorem sum_units_eq_card_filter_sub_card_filter {ι : Type*} (t : Finset ι) (s : ι → ℤˣ) :
    ∑ i ∈ t, (s i : ℤ) =
      ((t.filter fun i ↦ s i = 1).card : ℤ) - (t.filter fun i ↦ s i = -1).card := by
  rw [Finset.natCast_card_filter, Finset.natCast_card_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases units_eq_one_or (s i) with h | h <;> simp [h, Units.ext_iff]

/-- The sum of a family of integer units over a finite type is the number of indices at which it
is `1` minus the number of indices at which it is `-1`. -/
theorem finsum_units_eq_ncard_sub_ncard {ι : Type*} [Finite ι] (s : ι → ℤˣ) :
    ∑ᶠ i, (s i : ℤ) = ({i | s i = 1}.ncard : ℤ) - {i | s i = -1}.ncard := by
  have := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype, sum_units_eq_card_filter_sub_card_filter,
    ← Finset.coe_filter_univ, ← Finset.coe_filter_univ,
    Set.ncard_coe_finset, Set.ncard_coe_finset]

/-- The sum of a family of integer units over a finset is the cardinality of the finset minus twice
the number of indices in the finset at which it is `-1`. -/
theorem sum_units_eq_card_sub_two_mul_card_filter {ι : Type*} (t : Finset ι) (s : ι → ℤˣ) :
    ∑ i ∈ t, (s i : ℤ) = (t.card : ℤ) - 2 * (t.filter fun i ↦ s i = -1).card := by
  have h (i : ι) : (s i : ℤ) = 1 - 2 * if s i = -1 then 1 else 0 := by
    rcases units_eq_one_or (s i) with h | h <;> simp [h, Units.ext_iff]
  rw [Finset.sum_congr rfl fun i _ ↦ h i, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_boole]
  simp

end Int
