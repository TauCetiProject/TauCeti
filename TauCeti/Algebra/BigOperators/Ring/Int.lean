/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Int.Units
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Data.Set.Card

/-!
# Finite products and sums of integers

A finite product of integers taking values in `{-1, 1}` differs from `1` exactly when
it equals `-1`. The statement includes the empty product and imposes sign hypotheses
only on the factors in the indexing finset.

A finite sum of integer units is the number of terms equal to `1` minus the number of terms
equal to `-1`; over a finite type, it is the number of terms minus twice the number of terms
equal to `-1`.

The natural-number truncation `Int.toNat` of a finite sum of nonnegative integers is the sum of the
truncations.
-/

public section

namespace Int

/-- A finite product of integer signs differs from `1` exactly when it equals `-1`. -/
theorem prod_ne_one_iff_eq_neg_one {ι : Type*} {s : Finset ι} {f : ι → ℤ}
    (hf : ∀ i ∈ s, f i = 1 ∨ f i = -1) :
    (∏ i ∈ s, f i) ≠ 1 ↔ (∏ i ∈ s, f i) = -1 :=
  isUnit_ne_iff_eq_neg
    (IsUnit.prod_iff.mpr fun i hi ↦ isUnit_iff.mpr (hf i hi)) isUnit_one

/-- The sum of a family of integer units over a finite type is the number of indices at which it
is `1` minus the number of indices at which it is `-1`. -/
theorem finsum_units_eq_ncard_sub_ncard {ι : Type*} [Finite ι] (s : ι → ℤˣ) :
    ∑ᶠ i, (s i : ℤ) = ({i | s i = 1}.ncard : ℤ) - {i | s i = -1}.ncard := by
  classical
  have := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype, ← Finset.coe_filter_univ, ← Finset.coe_filter_univ,
    Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.natCast_card_filter,
    Finset.natCast_card_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases units_eq_one_or (s i) with h | h <;> simp [h, Units.ext_iff]

/-- The sum of a family of integer units over a finite type is the number of indices minus twice
the number of indices at which it is `-1`. -/
theorem sum_units_eq_card_sub_two_mul_card_filter {ι : Type*} [Fintype ι] (s : ι → ℤˣ) :
    ∑ i, (s i : ℤ) = Fintype.card ι - 2 * (Finset.univ.filter fun i ↦ s i = -1).card := by
  have h (i : ι) : (s i : ℤ) = 1 - 2 * if s i = -1 then 1 else 0 := by
    rcases units_eq_one_or (s i) with h | h <;> simp [h, Units.ext_iff]
  rw [Finset.sum_congr rfl fun i _ ↦ h i, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_boole]
  simp

/-- The natural-number truncation of a finite sum of nonnegative integers is the sum of the
truncations. -/
theorem toNat_sum_of_nonneg {ι : Type*} {s : Finset ι} {f : ι → ℤ} (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i).toNat = ∑ i ∈ s, (f i).toNat := by
  rw [← Int.ofNat_inj, Int.toNat_of_nonneg (Finset.sum_nonneg hf), Nat.cast_sum]
  exact Finset.sum_congr rfl fun i hi ↦ (Int.toNat_of_nonneg (hf i hi)).symm

end Int
