/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Matroid.CharacteristicPolynomial.Basic
public import TauCeti.Combinatorics.Matroid.Uniform

/-!
# The characteristic polynomials of free and uniform matroids

The characteristic polynomial of the free matroid on a set with `n` elements is `(X - 1) ^ n`, and
that of the uniform matroid `U_{k,n}` is `∑ i < k, (-1) ^ i (n choose i) (X ^ (k - i) - 1)`. Both
follow from Whitney's expansion over the subsets of the ground set.

## Main results

* `Matroid.characteristicPolynomial_freeOn`
* `Matroid.characteristicPolynomial_uniformOn`

## References

* B. Elias, N. Proudfoot and M. Wakefield, *The Kazhdan–Lusztig polynomial of a matroid*,
  arXiv:1412.7408v2, §2.4.
-/

public section

open Finset Polynomial

namespace Matroid

variable {α : Type*} {E : Set α} {k : ℕ}

/-- The characteristic polynomial of the free matroid on a finite set with `n` elements is
`(X - 1) ^ n`. -/
@[simp] theorem characteristicPolynomial_freeOn (E : Set α) [Finite E] :
    (freeOn E).characteristicPolynomial = (X - 1) ^ E.ncard := by
  have hrk {A : Set α} (hA : A ⊆ E) : ((freeOn E).eRk A).toNat = A.ncard := by
    rw [(freeOn_indep hA).eRk_eq_encard, Set.ncard_def]
  have hr : (freeOn E).eRank.toNat = E.ncard := by
    rw [← eRk_ground, freeOn_ground, hrk subset_rfl]
  rw [characteristicPolynomial_eq_sum, hr, sub_eq_neg_add,
    Set.ncard_eq_toFinset_card E E.toFinite, ← sum_pow_mul_eq_add_pow]
  refine sum_congr rfl fun A hA ↦ ?_
  rw [hrk (by simpa using hA), Set.ncard_coe_finset]

/-- The characteristic polynomial of a uniform matroid whose ground set is nonempty and has at least
as many elements as the rank. -/
theorem characteristicPolynomial_uniformOn [Finite E] (hE : E.Nonempty) (hk : k ≤ E.ncard) :
    (uniformOn E k).characteristicPolynomial =
      ∑ i ∈ range k, C ((-1) ^ i * (E.ncard.choose i : ℤ)) * (X ^ (k - i) - 1) := by
  have hrk {A : Set α} (hA : A ⊆ E) : ((uniformOn E k).eRk A).toNat = min A.ncard k := by
    rw [eRk_uniformOn, Set.inter_eq_left.2 hA, ← (E.toFinite.subset hA).cast_ncard_eq,
      ← (Nat.mono_cast (α := ℕ∞)).map_min, ENat.toNat_natCast]
  -- Collect the terms of Whitney's expansion by the number `i` of elements of the subset.
  have h₁ : (uniformOn E k).characteristicPolynomial =
      ∑ i ∈ range (E.ncard + 1),
        C ((-1) ^ i * (E.ncard.choose i : ℤ)) * X ^ (k - min i k) := by
    have hr : (uniformOn E k).eRank.toNat = k := by
      rw [← eRk_ground, uniformOn_ground, hrk subset_rfl, min_eq_right hk]
    rw [characteristicPolynomial_eq_sum, hr]
    trans ∑ A ∈ E.toFinite.toFinset.powerset, (-1 : ℤ[X]) ^ #A * X ^ (k - min #A k)
    · refine sum_congr (by simp only [uniformOn_ground]) fun A hA ↦ ?_
      rw [hrk (by simpa using hA), Set.ncard_coe_finset]
    · rw [sum_powerset_apply_card fun i ↦ (-1 : ℤ[X]) ^ i * X ^ (k - min i k),
        ← Set.ncard_eq_toFinset_card E]
      refine sum_congr rfl fun i _ ↦ ?_
      simp only [nsmul_eq_mul, map_mul, map_pow, map_neg, map_one, map_natCast]
      ring
  -- Subtract the alternating sum of the binomial coefficients, which vanishes. The terms with
  -- `k ≤ i` then cancel.
  have h₂ : ∑ i ∈ range (E.ncard + 1), C ((-1) ^ i * (E.ncard.choose i : ℤ)) = 0 := by
    rw [← map_sum, Int.alternating_sum_range_choose_of_ne
      ((Set.ncard_pos E.toFinite).2 hE).ne', map_zero]
  rw [h₁, ← sub_zero (∑ i ∈ _, _), ← h₂, ← sum_sub_distrib]
  refine (sum_subset_zero_on_sdiff (range_mono (by omega)) (fun i hi ↦ ?_) fun i hi ↦ ?_).symm
  · rw [min_eq_right (by simpa using hi : _ ∧ k ≤ i).2]
    simp
  · rw [min_eq_left (mem_range.1 hi).le, mul_sub, mul_one]

end Matroid
