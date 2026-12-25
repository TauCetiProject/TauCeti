/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Data.Fintype.Pi

import Mathlib.Data.Int.Order.Units

/-!
# Orthogonality of products of signs

For a finite type `ι`, the products `s ↦ ∏ i ∈ A, s i` over the subsets `A` of `ι` are the
characters of the group `ι → ℤˣ` of sign vectors. This file proves their orthogonality with values
in an arbitrary commutative ring, where the sum over the sign vectors cannot in general be
normalized.

## Main statements

* `TauCeti.sum_prod_units_mul_prod_units`: the sum over all sign vectors `s` of
  `(∏ i ∈ A, s i) * ∏ i ∈ B, s i` is `2 ^ |ι|` if `A = B` and `0` otherwise.
-/

public section

open Finset

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Orthogonality.** The sum over all signs `s : ι → ℤˣ` of the product of `s` over `A` and of `s`
over `B` is `2 ^ |ι|` if `A = B` and `0` otherwise. -/
theorem sum_prod_units_mul_prod_units {R : Type*} [CommRing R] (A B : Finset ι) :
    ∑ s : ι → ℤˣ, (∏ x ∈ A, ((s x : ℤ) : R)) * ∏ x ∈ B, ((s x : ℤ) : R) =
      if A = B then 2 ^ Fintype.card ι else 0 := by
  calc ∑ s : ι → ℤˣ, (∏ x ∈ A, ((s x : ℤ) : R)) * ∏ x ∈ B, ((s x : ℤ) : R)
      = ∑ s : ι → ℤˣ, ∏ x, (if x ∈ A then ((s x : ℤ) : R) else 1) *
          if x ∈ B then ((s x : ℤ) : R) else 1 := by
        simp only [prod_mul_distrib, prod_ite_mem, univ_inter]
    _ = ∏ x, ∑ u : ℤˣ, (if x ∈ A then ((u : ℤ) : R) else 1) *
          if x ∈ B then ((u : ℤ) : R) else 1 := by
        rw [prod_univ_sum, Fintype.piFinset_univ]
    _ = ∏ x, if (x ∈ A ↔ x ∈ B) then (2 : R) else 0 := by
        refine prod_congr rfl fun x _ ↦ ?_
        by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;>
          simp [hA, hB, UnitsInt.univ, sum_pair (show (1 : ℤˣ) ≠ -1 by decide),
            one_add_one_eq_two]
    _ = if A = B then 2 ^ Fintype.card ι else 0 := by
        split_ifs with h
        · simp [h, card_univ]
        · obtain ⟨x, hx⟩ := not_forall.1 fun h' ↦ h (Finset.ext h')
          exact prod_eq_zero (mem_univ x) (ite_eq_right hx)

end TauCeti
