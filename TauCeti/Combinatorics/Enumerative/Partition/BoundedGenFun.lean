/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import TauCeti.Algebra.Ring.QPochhammer.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.Data.Finset.Finsupp
import TauCeti.RingTheory.PowerSeries.Expand
import Mathlib.Data.Finsupp.Multiset

/-!
# Weighted generating series of bounded partitions

Weight each partition by a fixed element raised to its number of parts. Summing this weight over
partitions with all parts at most `k` gives the inverse of `(a X; X)_k`.

The finite-product statement follows the weighted partition series in the Apache-2.0
[AxiomMath HigherDyson3 formalization](https://github.com/AxiomMath/HigherDyson3/blob/1ac34d8d93279abed3204f7a63e87d8236599346/HigherDyson3/Dyson/PartitionSeriesInverse.lean#L23-L60).
The proof here uses Mathlib's multiset multiplicities and Tau Ceti's expanded-series formula.
-/

public section

open Finset PowerSeries

namespace Nat.Partition

/-- Count partitions with parts at most `k`, contributing the weight `a ^ p.parts.card` for a
partition `p`. The bound and weight are independent of the total size. -/
noncomputable def boundedPartGenFun {R : Type*} [Semiring R] (a : R) (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ p ∈ restricted n (· ≤ k), a ^ p.parts.card

/-- The coefficient of degree `n` sums the weights of the partitions of `n` with parts at most
`k`. -/
@[simp]
theorem coeff_boundedPartGenFun {R : Type*} [Semiring R] (a : R) (k n : ℕ) :
    coeff n (boundedPartGenFun a k) = ∑ p ∈ restricted n (· ≤ k), a ^ p.parts.card :=
  coeff_mk _ _

/-- The weighted series of the partitions with parts at most `0` is `1`: only the empty partition
contributes. -/
@[simp]
theorem boundedPartGenFun_zero_right {R : Type*} [Semiring R] (a : R) :
    boundedPartGenFun a 0 = 1 := by
  ext n
  rw [coeff_boundedPartGenFun, coeff_one]
  split_ifs with hn
  · subst hn
    simp [restricted]
  · refine sum_eq_zero fun p hp ↦ (hn ?_).elim
    rw [← p.parts_sum]
    exact Multiset.sum_eq_zero fun i hi ↦ Nat.le_zero.1 ((mem_filter.1 hp).2 i hi)

private theorem weightedPartSum {k : ℕ} {l : ℕ →₀ ℕ} (hl : l.support ⊆ Icc 1 k) :
    l.toMultiset.sum = ∑ i ∈ Icc 1 k, (i.toPNat' : ℕ) * l i := by
  rw [Finsupp.sum_toMultiset, Finsupp.sum_of_support_subset l hl _ (by simp)]
  exact sum_congr rfl fun i hi ↦ by simp [PNat.toPNat'_coe (mem_Icc.1 hi).1, Nat.mul_comm]

private theorem support_parts_toFinsupp_subset_Icc {k n : ℕ} {p : n.Partition}
    (hp : p ∈ restricted n (· ≤ k)) : p.parts.toFinsupp.support ⊆ Icc 1 k := by
  intro i hi
  have hmem : i ∈ p.parts := by
    simpa only [Multiset.toFinsupp_support, Multiset.mem_toFinset] using hi
  exact mem_Icc.2 ⟨p.parts_pos hmem, (mem_filter.1 hp).2 i hmem⟩

private def ofWeightedFinsuppAntidiag {k n : ℕ} {l : ℕ →₀ ℕ}
    (hl : l ∈ (Icc 1 k).weightedFinsuppAntidiag Nat.toPNat' n) : n.Partition :=
  ofSums n l.toMultiset
    ((weightedPartSum (mem_weightedFinsuppAntidiag.1 hl).1).trans
      (mem_weightedFinsuppAntidiag.1 hl).2)

private theorem parts_ofWeightedFinsuppAntidiag {k n : ℕ} {l : ℕ →₀ ℕ}
    (hl : l ∈ (Icc 1 k).weightedFinsuppAntidiag Nat.toPNat' n) :
    (ofWeightedFinsuppAntidiag hl).parts = l.toMultiset := by
  rw [ofWeightedFinsuppAntidiag, ofSums_parts, Multiset.filter_eq_self]
  intro i hi
  have hi' := (mem_weightedFinsuppAntidiag.1 hl).1 ((Finsupp.mem_toMultiset _ _).1 hi)
  exact Nat.ne_of_gt (mem_Icc.1 hi').1

/-- A sum weighted by the number of parts of bounded partitions can be indexed by their
multiplicity functions, with total multiplicity equal to the number of parts. -/
theorem sum_restricted_eq_sum_weightedFinsuppAntidiag {A : Type*} [AddCommMonoid A]
    (weight : ℕ → A) (k n : ℕ) :
    (∑ p ∈ restricted n (· ≤ k), weight p.parts.card) =
      ∑ l ∈ (Icc 1 k).weightedFinsuppAntidiag Nat.toPNat' n, weight (∑ i ∈ Icc 1 k, l i) := by
  refine sum_bij' (fun p _ ↦ p.parts.toFinsupp)
    (fun _ hl ↦ ofWeightedFinsuppAntidiag hl) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have hsub := support_parts_toFinsupp_subset_Icc hp
    refine mem_weightedFinsuppAntidiag.2 ⟨hsub, ?_⟩
    rw [← weightedPartSum hsub, Multiset.toFinsupp_toMultiset, p.parts_sum]
  · intro l hl
    have hsupp := (mem_weightedFinsuppAntidiag.1 hl).1
    refine mem_filter.2 ⟨mem_univ _, fun i hi ↦ ?_⟩
    rw [parts_ofWeightedFinsuppAntidiag] at hi
    exact (mem_Icc.1 (hsupp ((Finsupp.mem_toMultiset _ _).1 hi))).2
  · intro p _
    exact Partition.ext (by rw [parts_ofWeightedFinsuppAntidiag, Multiset.toFinsupp_toMultiset])
  · intro l _
    rw [parts_ofWeightedFinsuppAntidiag, Finsupp.toMultiset_toFinsupp]
  · intro p hp
    congr 1
    have hsub := support_parts_toFinsupp_subset_Icc hp
    simpa only [id_eq, Multiset.toFinsupp_sum_eq] using
      Finsupp.sum_of_support_subset _ hsub (fun _ ↦ id) (by simp)

/-- The weighted bounded partition series is a multiplicative inverse of the finite
q-Pochhammer product `(a X; X)_k`. -/
theorem boundedPartGenFun_mul_qPochhammer {R : Type*} [CommRing R] (a : R) (k : ℕ) :
    boundedPartGenFun a k * TauCeti.qPochhammer (C a * X) X k = 1 := by
  have hseries : boundedPartGenFun a k =
      ∏ i ∈ Icc 1 k, expand i.toPNat' i.toPNat'.ne_zero
        (PowerSeries.mk fun j ↦ a ^ j) := by
    apply PowerSeries.ext
    intro n
    rw [coeff_boundedPartGenFun, sum_restricted_eq_sum_weightedFinsuppAntidiag, coeff_prod_expand]
    simp only [coeff_mk, prod_pow_eq_pow_sum]
  rw [hseries, TauCeti.qPochhammer_mul_eq_prod_Icc, ← prod_mul_distrib]
  refine prod_eq_one fun i hi ↦ ?_
  have hfactor : (1 - C a * X ^ i : R⟦X⟧) = 1 - C a * X ^ (i.toPNat' : ℕ) :=
    congrArg (fun p ↦ 1 - C a * X ^ p) (PNat.toPNat'_coe (mem_Icc.1 hi).1).symm
  rw [hfactor]
  exact expand_mk_pow_mul_one_sub_C_mul_X_pow_eq_one _ _ a

/-- The weighted bounded partition series is the formal inverse with constant coefficient one of
the finite q-Pochhammer product. -/
theorem boundedPartGenFun_eq_invOfUnit_qPochhammer {R : Type*} [CommRing R] (a : R) (k : ℕ) :
    boundedPartGenFun a k = (TauCeti.qPochhammer (C a * X) X k).invOfUnit 1 := by
  refine left_inv_eq_right_inv (boundedPartGenFun_mul_qPochhammer a k) (mul_invOfUnit _ _ ?_)
  rw [TauCeti.qPochhammer_mul_eq_prod_Icc, map_prod]
  refine prod_eq_one fun i hi ↦ ?_
  have hi0 : i ≠ 0 := by have := (mem_Icc.1 hi).1; omega
  simp [hi0]

end Nat.Partition
