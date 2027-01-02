/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Algebra.BigOperators.Finset.Filter
import TauCeti.Data.Fin.PartialProd

/-!
# Finite sums of integers

A sum over the group `ℤˣ` of integer units is the sum of the values at `1` and `-1`
(`Int.sum_univ_units`, multiplicatively `Int.prod_univ_units`).

A finite sum of integer units over a finset is the cardinality of the finset minus twice the number
of terms equal to `-1` (`Finset.sum_units_eq_card_sub_two_mul_card_filter`), and equally the number
of terms equal to `1` minus the number of terms equal to `-1`
(`Finset.sum_units_eq_card_filter_sub_card_filter`). Over a finite type, the `finsum` form expresses
this as the difference of set cardinalities (`Int.finsum_units_eq_ncard_sub_ncard`). In a ring of
characteristic two such a sum is the number of its terms (`Int.cast_finsum_units_eq_natCard`).
Every finset carries signs `±1` whose sum is the parity of its cardinality
(`Finset.exists_sum_units_eq_card_mod_two`). The same sum is twice the number of terms equal to
`1` minus the cardinality (`Finset.sum_units_eq_two_mul_card_filter_sub_card`). Weighting each sign
function by a power of `x` for the number of positive signs gives `(1 + x) ^ Fintype.card ι`
(`Int.sum_units_pow_card_filter_eq_one_add_pow`). For a tuple of signs,
`Fin.partialSum_last_units` gives its final partial sum in terms of the positive signs.

The natural-number truncation `Int.toNat` of a finite sum of nonnegative integers is the sum of the
truncations (`Int.toNat_sum_of_nonneg`).
-/

public section

namespace Finset

/-- The sum of a family of integer units over a finset is the cardinality of the finset minus twice
the number of indices in the finset at which it is `-1`. -/
theorem sum_units_eq_card_sub_two_mul_card_filter {ι : Type*} (t : Finset ι) (s : ι → ℤˣ) :
    ∑ i ∈ t, (s i : ℤ) = (t.card : ℤ) - 2 * (t.filter fun i ↦ s i = -1).card := by
  have h (i : ι) : (s i : ℤ) = if s i = -1 then -1 else 1 := by
    rcases Int.units_eq_one_or (s i) with hi | hi <;> simp [hi, Units.ext_iff]
  rw [sum_congr rfl fun i _ ↦ h i, sum_ite_eq_card_nsmul_add]
  simp only [nsmul_eq_mul]
  omega

/-- The sum of a family of integer units over a finset is the number of indices in the finset at
which it is `1` minus the number of indices at which it is `-1`. -/
theorem sum_units_eq_card_filter_sub_card_filter {ι : Type*} (t : Finset ι) (s : ι → ℤˣ) :
    ∑ i ∈ t, (s i : ℤ) =
      ((t.filter fun i ↦ s i = 1).card : ℤ) - (t.filter fun i ↦ s i = -1).card := by
  have hnot : (t.filter fun i ↦ ¬s i = -1) = t.filter fun i ↦ s i = 1 :=
    filter_congr fun i _ ↦ by simp [Int.units_ne_iff_eq_neg]
  have hcard := card_filter_add_card_filter_not (s := t) fun i ↦ s i = -1
  rw [sum_units_eq_card_sub_two_mul_card_filter, hnot] at *
  omega

/-- The sum of a family of integer units over a finset is twice the number of indices at which
it is `1` minus the cardinality of the finset. -/
theorem sum_units_eq_two_mul_card_filter_sub_card {ι : Type*} (t : Finset ι) (s : ι → ℤˣ) :
    ∑ i ∈ t, (s i : ℤ) = 2 * (t.filter fun i ↦ s i = 1).card - (t.card : ℤ) := by
  have h₁ := sum_units_eq_card_filter_sub_card_filter t s
  have h₂ := sum_units_eq_card_sub_two_mul_card_filter t s
  omega

/-- A finite sum of signs has the parity of the number of summands: it is the image of
an integer of the form `t.card + 2 * j`. -/
theorem _root_.Finset.exists_sum_eq_card_add_two_mul_of_sign {ι R : Type*}
    [AddCommGroupWithOne R] (t : Finset ι) {x : ι → R} (hx : ∀ i ∈ t, x i = 1 ∨ x i = -1) :
    ∃ j : ℤ, ∑ i ∈ t, x i = ((t.card + 2 * j : ℤ) : R) := by
  classical
  let s : ι → ℤˣ := fun i ↦ if x i = 1 then 1 else -1
  have hs : ∀ i ∈ t, x i = ((s i : ℤ) : R) := by
    intro i hi
    by_cases h : x i = 1
    · simp [s, h]
    · simpa [s, h] using (hx i hi).resolve_left h
  refine ⟨-((t.filter fun i ↦ s i = -1).card : ℤ), ?_⟩
  rw [Finset.sum_congr rfl hs, ← Int.cast_sum, sum_units_eq_card_sub_two_mul_card_filter,
    mul_neg, sub_eq_add_neg]

/-- Every finite set carries a sign function whose sum over the set is the parity of its
cardinality. -/
theorem exists_sum_units_eq_card_mod_two {α : Type*} (s : Finset α) :
    ∃ ε : α → ℤˣ, ∑ a ∈ s, (ε a : ℤ) = (s.card % 2 : ℕ) := by
  classical
  obtain ⟨t, hts, ht⟩ := exists_subset_card_eq (Nat.div_le_self s.card 2)
  refine ⟨fun a ↦ if a ∈ t then -1 else 1, ?_⟩
  have hfilter : (s.filter fun a ↦ (if a ∈ t then -1 else 1 : ℤˣ) = -1) = t := by
    ext a
    by_cases ha : a ∈ t
    · simp [ha, hts ha]
    · simp [ha, Units.ext_iff]
  rw [sum_units_eq_card_sub_two_mul_card_filter, hfilter, ht]
  omega

end Finset

namespace Fin

open Finset

/-- The final partial sum of a tuple of integer units is twice the number of positive signs
minus the length of the tuple. -/
theorem partialSum_last_units {n : ℕ} (s : Fin n → ℤˣ) :
    partialSum (fun i ↦ (s i : ℤ)) (last n) = 2 * #{i | s i = 1} - n := by
  rw [partialSum_last, Finset.sum_units_eq_two_mul_card_filter_sub_card, Finset.card_univ,
    Fintype.card_fin]

end Fin

namespace Int

/-- A product over the integer units is the product of the values at `1` and `-1`. -/
@[to_additive sum_univ_units /-- A sum over the integer units is the sum of the values at `1` and
`-1`. -/]
theorem prod_univ_units {M : Type*} [CommMonoid M] (f : ℤˣ → M) : ∏ u, f u = f 1 * f (-1) := by
  rw [UnitsInt.univ, Finset.prod_pair (by decide)]

/-- The sum of a family of integer units over a finite type is the number of indices at which it
is `1` minus the number of indices at which it is `-1`. -/
theorem finsum_units_eq_ncard_sub_ncard {ι : Type*} [Finite ι] (s : ι → ℤˣ) :
    ∑ᶠ i, (s i : ℤ) = ({i | s i = 1}.ncard : ℤ) - {i | s i = -1}.ncard := by
  have := Fintype.ofFinite ι
  simp only [finsum_eq_sum_of_fintype, Finset.sum_units_eq_card_filter_sub_card_filter,
    Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]

/-- **A sum of signs reduces modulo two to the number of its terms.** In a ring of characteristic
two, the image of the `finsum` of a family of integer units is the cardinality of the index type;
for an infinite index type both are zero. -/
theorem cast_finsum_units_eq_natCard {ι : Type*} (R : Type*) [NonAssocRing R] [CharP R 2]
    (s : ι → ℤˣ) : ((∑ᶠ i, (s i : ℤ) : ℤ) : R) = Nat.card ι := by
  cases finite_or_infinite ι
  · have := Fintype.ofFinite ι
    rw [finsum_eq_sum_of_fintype, Finset.sum_units_eq_card_sub_two_mul_card_filter]
    simp [CharTwo.two_eq_zero]
  · rw [finsum_of_infinite_support, Nat.card_eq_zero_of_infinite]
    · simp
    · rw [Function.support_eq_univ fun i ↦ (s i).ne_zero]
      exact Set.infinite_univ

/-- The generating function of sign assignments on a finite type, weighted by `x` to the number
of positive signs, is `(1 + x) ^ Fintype.card ι`. -/
theorem sum_units_pow_card_filter_eq_one_add_pow {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] (x : R) :
    ∑ s : ι → ℤˣ, x ^ (Finset.univ.filter fun i ↦ s i = 1).card =
      (1 + x) ^ Fintype.card ι := by
  have h : ∑ u : ℤˣ, (if u = 1 then x else 1) = 1 + x := by
    rw [sum_univ_units]
    have hne : (-1 : ℤˣ) ≠ 1 := by decide
    simp [hne, add_comm]
  rw [← Finset.card_univ, ← Finset.prod_const (s := (Finset.univ : Finset ι)), ← h,
    Fintype.prod_sum]
  simp [Finset.prod_ite]

/-- The natural-number truncation of a finite sum of nonnegative integers is the sum of the
truncations. -/
theorem toNat_sum_of_nonneg {ι : Type*} {s : Finset ι} {f : ι → ℤ} (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i).toNat = ∑ i ∈ s, (f i).toNat := by
  rw [← Int.ofNat_inj, Int.toNat_of_nonneg (Finset.sum_nonneg hf), Nat.cast_sum]
  exact Finset.sum_congr rfl fun i hi ↦ (Int.toNat_of_nonneg (hf i hi)).symm

end Int
