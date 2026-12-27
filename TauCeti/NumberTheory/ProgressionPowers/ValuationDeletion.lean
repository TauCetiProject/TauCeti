/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ProgressionPowers.SignedFactorization
import Mathlib.Algebra.BigOperators.Associated
import TauCeti.Data.Nat.Factorial.BigOperators

/-!
# Maximal-valuation deletion in a primitive progression

Let `A i` be positive divisors of the absolute terms of a primitive progression of length
`k`, supported on primes strictly below `k`. From any set of indices `J`, remove for each
prime occurring in these coefficients the first index where its valuation is maximal.
The remaining set `valuationDeletion A J k` loses at most one index per prime below `k`,
and its coefficient product divides `(k - 1)!`.

For each prime `p`, the removed index `j` can be different. The full `p`-part of each
surviving coefficient `A i` divides both terms at `i` and `j`, so it divides the distance
between these indices. The product of all distances to `j`, excluding `j` itself, is
`j! (k - 1 - j)!` by `Nat.prod_erase_abs_natCast_sub`.

This bounds the product of the small-prime coefficients in a signed factorization, and also
applies to powerfree coefficients in products of consecutive integers.

## References

* M. A. Bennett and S. Siksek, *A conjecture of Erdős, supersingular primes and short
  character sums*, Ann. of Math. (2) 191 (2020), proof of Proposition 9.1, p. 384,
  and A. Granville's addendum, §12.
* P. Erdős and J. L. Selfridge, *The product of consecutive integers is never a power*,
  Illinois J. Math. 19 (1975), Lemma 2.
-/

public section

namespace TauCeti.ProgressionPowers

open Finset

/-- The least index in `J` maximizing the `p`-adic valuation of `A i`, or zero for empty
`J`. Zero coefficients participate with the default valuation of `padicValNat`. -/
def leastMaxValuationIndex (A : ℕ → ℕ) (J : Finset ℕ) (p : ℕ) : ℕ :=
  if hJ : J.Nonempty then
    (J.filter fun i ↦ ∀ j ∈ J, padicValNat p (A j) ≤ padicValNat p (A i)).min' (by
      obtain ⟨i, hi, hmax⟩ := J.exists_max_image (fun j ↦ padicValNat p (A j)) hJ
      exact ⟨i, mem_filter.mpr ⟨hi, hmax⟩⟩)
  else 0

variable {A : ℕ → ℕ} {J : Finset ℕ} {i k p : ℕ}

/-- Compute the selected index as the minimum of the valuation maximizers, or zero on ∅. -/
theorem leastMaxValuationIndex_def :
    leastMaxValuationIndex A J p =
      if hJ : J.Nonempty then
        (J.filter fun i ↦ ∀ j ∈ J, padicValNat p (A j) ≤ padicValNat p (A i)).min'
          (filter_nonempty_iff.mpr (J.exists_max_image (fun j ↦ padicValNat p (A j)) hJ))
      else 0 :=
  (rfl)

@[simp] theorem leastMaxValuationIndex_empty (A : ℕ → ℕ) (p : ℕ) :
    leastMaxValuationIndex A ∅ p = 0 := by
  simp [leastMaxValuationIndex]

/-- On a nonempty set, the selected index is the least of all maximizers. -/
theorem isLeast_leastMaxValuationIndex (hJ : J.Nonempty) :
    IsLeast {i ∈ J | ∀ j ∈ J, padicValNat p (A j) ≤ padicValNat p (A i)}
      (leastMaxValuationIndex A J p) := by
  rw [leastMaxValuationIndex, dite_eq_left hJ, ← coe_filter]
  exact isLeast_min' _ _

/-- The selected index belongs to the original nonempty set. -/
theorem leastMaxValuationIndex_mem (hJ : J.Nonempty) : leastMaxValuationIndex A J p ∈ J :=
  (isLeast_leastMaxValuationIndex hJ).1.1

/-- The valuation at the selected index dominates every valuation on `J`. -/
theorem padicValNat_le_padicValNat_leastMaxValuationIndex (hi : i ∈ J) :
    padicValNat p (A i) ≤ padicValNat p (A (leastMaxValuationIndex A J p)) :=
  (isLeast_leastMaxValuationIndex ⟨i, hi⟩).1.2 i hi

/-- An index tied with the selected index cannot precede it. -/
theorem leastMaxValuationIndex_le_of_le (hi : i ∈ J)
    (hle : padicValNat p (A (leastMaxValuationIndex A J p)) ≤ padicValNat p (A i)) :
    leastMaxValuationIndex A J p ≤ i :=
  (isLeast_leastMaxValuationIndex ⟨i, hi⟩).2
    ⟨hi, fun _ hj ↦ (padicValNat_le_padicValNat_leastMaxValuationIndex hj).trans hle⟩

@[simp] theorem leastMaxValuationIndex_singleton (A : ℕ → ℕ) (i p : ℕ) :
    leastMaxValuationIndex A {i} p = i :=
  mem_singleton.mp (leastMaxValuationIndex_mem (singleton_nonempty i))

/-- Indices left after deleting, for every prime below `k` dividing some coefficient on `J`,
the least index where that prime's valuation is maximal. -/
def valuationDeletion (A : ℕ → ℕ) (J : Finset ℕ) (k : ℕ) : Finset ℕ :=
  J \ (k.primesBelow.filter fun p ↦ ∃ j ∈ J, p ∣ A j).image (leastMaxValuationIndex A J)

theorem valuationDeletion_def :
    valuationDeletion A J k =
      J \ (k.primesBelow.filter fun p ↦ ∃ j ∈ J, p ∣ A j).image (leastMaxValuationIndex A J) :=
  (rfl)

@[simp] theorem mem_valuationDeletion :
    i ∈ valuationDeletion A J k ↔
      i ∈ J ∧ ∀ p ∈ k.primesBelow, (∃ j ∈ J, p ∣ A j) → i ≠ leastMaxValuationIndex A J p := by
  simp [valuationDeletion_def, eq_comm]

theorem valuationDeletion_subset : valuationDeletion A J k ⊆ J :=
  fun _ hi ↦ (mem_valuationDeletion.mp hi).1

@[simp] theorem valuationDeletion_empty (A : ℕ → ℕ) (k : ℕ) :
    valuationDeletion A ∅ k = ∅ :=
  subset_empty.mp valuationDeletion_subset

/-- No index is deleted when all the coefficients on `J` are one. -/
theorem valuationDeletion_eq_self_of_eq_one (hA : ∀ i ∈ J, A i = 1) :
    valuationDeletion A J k = J := by
  refine Subset.antisymm valuationDeletion_subset fun i hi ↦ mem_valuationDeletion.mpr ⟨hi, ?_⟩
  rintro p hp ⟨j, hj, hd⟩
  rw [hA j hj] at hd
  exact ((Nat.mem_primesBelow.mp hp).2.not_dvd_one hd).elim

/-- At most one index is lost per prime strictly below the length. -/
theorem le_card_valuationDeletion :
    #J - #k.primesBelow ≤ #(valuationDeletion A J k) := by
  rw [valuationDeletion_def]
  exact le_trans (Nat.sub_le_sub_left (card_image_le.trans (card_filter_le ..)) _)
    (le_card_sdiff ..)

variable {n d : ℤ}

/-- The power of `p` contributed by a coefficient divides the distance to the chosen
maximizer. This step works for composite bases as well. -/
theorem pow_multiplicity_dvd_dist_leastMaxValuationIndex (h : n.gcd d = 1)
    (hd : ∀ i ∈ J, A i ∣ (n.progressionTerm d i).natAbs) (hi : i ∈ J) :
    p ^ multiplicity p (A i) ∣ Nat.dist (leastMaxValuationIndex A J p) i := by
  let j := leastMaxValuationIndex A J p
  have hle : multiplicity p (A i) ≤ multiplicity p (A j) := by
    simp only [← Nat.padicValNat_def]
    exact padicValNat_le_padicValNat_leastMaxValuationIndex hi
  have hj : j ∈ J := leastMaxValuationIndex_mem ⟨i, hi⟩
  have hdj := (pow_dvd_pow p hle).trans ((pow_multiplicity_dvd _ _).trans (hd j hj))
  have hdi := (pow_multiplicity_dvd p _).trans (hd i hi)
  exact (Int.dvd_gcd (Int.ofNat_dvd_left.mpr hdj) (Int.ofNat_dvd_left.mpr hdi)).trans
    (Int.gcd_progressionTerm_dvd_dist h j i)

/-- **Maximal-valuation deletion.** For smooth divisors of terms of a primitive progression,
the product remaining after deletion divides the factorial of the length minus one.
Only coefficients at indices in `J` are constrained. -/
theorem prod_valuationDeletion_dvd_factorial (h : n.gcd d = 1) (hJ : J ⊆ range k)
    (hs : ∀ i ∈ J, A i ∈ k.smoothNumbers)
    (hd : ∀ i ∈ J, A i ∣ (n.progressionTerm d i).natAbs) :
    (∏ i ∈ valuationDeletion A J k, A i) ∣ (k - 1).factorial := by
  have hne : ∀ i ∈ valuationDeletion A J k, A i ≠ 0 :=
    fun i hi ↦ Nat.ne_zero_of_mem_smoothNumbers (hs i (valuationDeletion_subset hi))
  rw [← Nat.factorization_prime_le_iff_dvd (prod_ne_zero_iff.mpr hne) (Nat.factorial_ne_zero _)]
  intro p hp
  by_cases hdiv : p ∣ ∏ i ∈ valuationDeletion A J k, A i
  · obtain ⟨i, hi, hpi⟩ := (hp.prime.dvd_finsetProd_iff A).mp hdiv
    have hiJ := valuationDeletion_subset hi
    have hpk := Nat.primeFactors_subset_of_mem_smoothNumbers (hs i hiJ)
      (Nat.mem_primeFactors.mpr ⟨hp, hpi, hne i hi⟩)
    -- This prime occurs on the original set, so its maximizer has been removed.
    let j := leastMaxValuationIndex A J p
    have hj : j < k := mem_range.mp (hJ (leastMaxValuationIndex_mem ⟨i, hiJ⟩))
    have hsub : valuationDeletion A J k ⊆ (range k).erase j := by
      intro r hr
      obtain ⟨hrJ, havoid⟩ := mem_valuationDeletion.mp hr
      exact mem_erase.mpr ⟨havoid p hpk ⟨i, hiJ, hpi⟩, hJ hrJ⟩
    -- Compare all surviving powers of this prime with the distances to j.
    rw [← hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _),
      Nat.factorization_prod_apply hne, ← prod_pow_eq_pow_sum]
    simp_rw [Nat.factorization_def _ hp]
    have hj' : j ≤ k - 1 := by omega
    refine dvd_trans (prod_dvd_prod_of_dvd _ (Nat.dist j) fun r hr ↦
      pow_multiplicity_dvd_dist_leastMaxValuationIndex h hd (valuationDeletion_subset hr)) ?_
    refine (prod_dvd_prod_of_subset _ _ _ hsub).trans ?_
    refine dvd_trans ?_ (Nat.factorial_mul_factorial_dvd_factorial hj')
    rw [← Int.natCast_dvd_natCast, Nat.cast_prod, Nat.cast_mul,
      ← Nat.prod_erase_abs_natCast_sub hj', Nat.sub_add_cancel (by omega : 1 ≤ k)]
    refine dvd_of_eq (prod_congr rfl fun r _ ↦ ?_)
    rw [← Int.natCast_natAbs]
    unfold Nat.dist
    omega
  · rw [Nat.factorization_eq_zero_of_not_dvd hdiv]
    exact Nat.zero_le _

/-- A subset of the prescribed size can be retained, even if several primes pick the same
index. This is the fixed-cardinality form of deletion for consecutive products. -/
theorem exists_subset_card_eq_prod_dvd_factorial (h : n.gcd d = 1) (hJ : J ⊆ range k)
    (hs : ∀ i ∈ J, A i ∈ k.smoothNumbers)
    (hd : ∀ i ∈ J, A i ∣ (n.progressionTerm d i).natAbs) :
    ∃ S ⊆ J, #S = #J - #k.primesBelow ∧ (∏ i ∈ S, A i) ∣ (k - 1).factorial := by
  obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq
    (le_card_valuationDeletion (A := A) (J := J) (k := k))
  exact ⟨S, hS.trans valuationDeletion_subset, hcard,
    (prod_dvd_prod_of_subset _ _ _ hS).trans (prod_valuationDeletion_dvd_factorial h hJ hs hd)⟩

/-- In a signed factorization of a primitive progression, one can retain exactly
`#T - #k.primesBelow` indices in `T` with coefficient product dividing `(k - 1)!`. -/
theorem IsSignedFactorization.exists_subset_card_eq_prod_dvd_factorial
    {ℓ : ℕ} {B : Fin k → ℕ} {z : Fin k → ℤ} (hf : IsSignedFactorization n d k ℓ B z)
    (h : n.gcd d = 1) (T : Finset (Fin k)) :
    ∃ S ⊆ T, #S = #T - #k.primesBelow ∧ (∏ i ∈ S, B i) ∣ (k - 1).factorial := by
  have hT : T.map Fin.valEmbedding ⊆ range k := by
    simp [subset_iff]
  let C (i : ℕ) := (n.progressionTerm d i).natAbs.smoothPart k
  obtain ⟨S, hS, hcard, hprod⟩ := ProgressionPowers.exists_subset_card_eq_prod_dvd_factorial
    (A := C) h hT (fun _ _ ↦ Nat.smoothPart_mem_smoothNumbers ..)
    (fun _ _ ↦ Nat.smoothPart_dvd ..)
  obtain ⟨U, hU, rfl⟩ := Finset.subset_map_iff.mp hS
  refine ⟨U, hU, by simpa only [card_map] using hcard, ?_⟩
  simpa only [prod_map, hf.coeff_eq_smoothPart, C, Fin.valEmbedding_apply] using hprod

/-! ### Examples -/

-- The singleton is selected even when its coefficient is zero.
example : leastMaxValuationIndex (fun _ ↦ 0) {3} 2 = 3 := by simp

-- Equal zero valuations are resolved in favor of the smaller index.
example : leastMaxValuationIndex (fun _ ↦ 1) {2, 5} 2 = 2 := by decide +kernel

-- The coefficients 1, 2, 3, 4, 1 leave just 1, 2, 1 after deletion at 2 and 3.
example :
    let A (i : ℕ) := if i = 4 then 1 else i + 1
    let S := valuationDeletion A (range 5) 5
    S = {0, 1, 4} ∧ (∏ i ∈ S, A i) = 2 ∧ (∏ i ∈ S, A i) ∣ 24 := by
  decide +kernel

-- For coefficients 1, 2, 1, 2 only the first occurrence of 2 is deleted.
example : valuationDeletion (fun i ↦ i % 2 + 1) (range 4) 4 = {0, 2, 3} := by decide +kernel

end TauCeti.ProgressionPowers
