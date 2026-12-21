/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Set.Card
public import TauCeti.Combinatorics.Young.BoxLattice.RankGeneratingFunction

import TauCeti.Data.Finsupp.Multiset
import TauCeti.Combinatorics.Young.OfRowLens
import TauCeti.Combinatorics.Young.Partitions

/-!
# Partitions in a box

`TauCeti.boxPartitionCount k d N` is the number of partitions of the integer `N` into at most `k`
parts, each at most `d`, and `0` for `N < 0`; these are the partitions whose Young diagram fits in
a box with `k` rows and `d` columns. The integer argument lets the count be used at `N - 1` for
`N = 0`, as in the Cayley–Sylvester formula for the dimension of the invariants of degree `k` of the
binary form of degree `d`, `p(k, d; dk/2) - p(k, d; dk/2 - 1)`.

For `N ≥ 0` this is the number of elements of rank `N` of Young's lattice `L(k, d)`
(`TauCeti.YoungBox k d`), which is the coefficient of `t ^ N` in the Gaussian polynomial
`[k+d k]`. The symmetry `[k+d k] = [k+d d]` of the Gaussian polynomials then makes the count
symmetric in `k` and `d`, which is the combinatorial content of Hermite reciprocity.

The count also computes the weight spaces of the polynomials of degree `k` in the coefficients
`a₀, …, a_d` of a binary form: a monomial `∏ aᵢ ^ sᵢ` of degree `k` corresponds to the multiset
with `sᵢ` copies of `i`, that is, to `k` numbers in `[0, d]`, and its nonzero entries are the
parts of a partition of `∑ i sᵢ` into at most `k` parts, each at most `d`. So there are
`boxPartitionCount k d N` exponent vectors `s : Fin (d + 1) →₀ ℕ` of degree `k` with
`∑ i sᵢ = N`.

## Main definitions

* `TauCeti.boxPartitionCount k d N`: the number of partitions of `N` into at most `k` parts, each
  at most `d`, and `0` for `N < 0`.

## Main results

* `TauCeti.boxPartitionCount_natCast`: for a natural number `N`, the count of the partitions of
  `N` with at most `k` parts, each at most `d`.
* `TauCeti.boxPartitionCount_natCast_eq_card_filter_grade`: the number of elements of rank `N` of
  Young's lattice `L(k, d)`.
* `TauCeti.boxPartitionCount_natCast_eq_coeff_gaussianPoly`: the coefficient of `t ^ N` in the
  Gaussian polynomial `[k+d k]`.
* `TauCeti.boxPartitionCount_comm`: `boxPartitionCount k d N = boxPartitionCount d k N`.
* `TauCeti.ncard_setOf_degree_eq_and_weight_eq`: there are `boxPartitionCount k d N` exponent
  vectors `s : Fin (d + 1) →₀ ℕ` of degree `k` with `∑ i, i * s i = N`.

## References

* B. Sturmfels, *Algorithms in Invariant Theory*, 2nd ed., Springer, 2008, §4.2, where
  `p(k, d; N)` counts the partitions of `N` into at most `k` parts, each at most `d`
  (Corollary 4.2.8).
* R. P. Stanley, *Algebraic Combinatorics: Walks, Trees, Tableaux, and More*, Springer, 2013,
  Chapter 6, for Young's lattice `L(m, n)` and its rank-generating function.
-/

public section

open Finset

namespace TauCeti

/-- The number of partitions of `N` into at most `k` parts, each at most `d`; it is `0` for
negative `N`. For `N ≥ 0` it is the number of elements of rank `N` of Young's lattice `L(k, d)`
(`TauCeti.boxPartitionCount_natCast_eq_card_filter_grade`), and the number of partitions with at
most `k` parts in Mathlib's `Nat.Partition.restricted`, for the condition that a part is at most
`d`. -/
def boxPartitionCount (k d : ℕ) (N : ℤ) : ℕ :=
  if N < 0 then 0 else
    (Finset.univ.filter fun μ : Nat.Partition N.toNat ↦
      μ.parts.card ≤ k ∧ ∀ i ∈ μ.parts, i ≤ d).card

/-- There are no partitions of a negative integer. -/
@[simp]
theorem boxPartitionCount_of_neg {k d : ℕ} {N : ℤ} (hN : N < 0) : boxPartitionCount k d N = 0 := by
  simp [boxPartitionCount, hN]

/-- For a natural number `N`, `boxPartitionCount k d N` counts the partitions of `N` with at most
`k` parts, each at most `d`. -/
theorem boxPartitionCount_natCast (k d N : ℕ) :
    boxPartitionCount k d N = #{μ : N.Partition | μ.parts.card ≤ k ∧ ∀ i ∈ μ.parts, i ≤ d} := by
  simp [boxPartitionCount]

/-- The empty partition is the only partition of `0`, and it fits in every box. -/
@[simp]
theorem boxPartitionCount_zero (k d : ℕ) : boxPartitionCount k d 0 = 1 := by
  rw [← Nat.cast_zero, boxPartitionCount_natCast, filter_true_of_mem fun μ _ ↦ by simp, card_univ,
    Fintype.card_unique]

section YoungBox

open YoungDiagram

/-- A partition fits in the box with `k` rows and `d` columns exactly when its Young diagram has
at most `k` rows and a first row of length at most `d`. -/
private theorem card_parts_le_and_forall_le_iff {N k d : ℕ} (μ : N.Partition) :
    (μ.parts.card ≤ k ∧ ∀ i ∈ μ.parts, i ≤ d) ↔
      (ofPartition μ).colLen 0 ≤ k ∧ (ofPartition μ).rowLen 0 ≤ d := by
  rw [colLen_zero_ofPartition, rowLen_zero_ofPartition, Multiset.sup_le]

/-- The rows of the Young diagram of a partition fitting in the box with `k` rows and `d` columns,
as an element of `L(k, d)`. -/
private def youngBoxOfPartition {N k d : ℕ} (μ : N.Partition) (hd : (ofPartition μ).rowLen 0 ≤ d) :
    YoungBox k d :=
  ⟨fun r ↦ ⟨(ofPartition μ).rowLen r, Nat.lt_succ_of_le
    (((ofPartition μ).rowLen_anti 0 r (Nat.zero_le _)).trans hd)⟩,
    fun _ _ h ↦ Fin.mk_le_mk.2 ((ofPartition μ).rowLen_anti _ _ h)⟩

/-- The partition of `N` whose Young diagram has the rows of an element of `L(k, d)` of rank
`N`. -/
private def partitionOfYoungBox {N k d : ℕ} (l : YoungBox k d) (hl : grade ℕ l = N) :
    N.Partition :=
  (ofRowLensFin (fun r ↦ (l.val r : ℕ))
    (Fin.val_strictMono.monotone.comp_antitone l.property)).toPartition (by
      rw [card_ofRowLensFin, ← hl, YoungBox.grade_eq_sum])

/-- **Partitions in a box are the elements of Young's lattice**: for a natural number `N`,
`boxPartitionCount k d N` is the number of elements of rank `N` of `L(k, d)`. -/
theorem boxPartitionCount_natCast_eq_card_filter_grade (k d N : ℕ) :
    boxPartitionCount k d N = #{l : YoungBox k d | grade ℕ l = N} := by
  rw [boxPartitionCount_natCast]
  refine card_bij' (fun μ hμ ↦ youngBoxOfPartition μ
      ((card_parts_le_and_forall_le_iff μ).1 (mem_filter.1 hμ).2).2)
    (fun l hl ↦ partitionOfYoungBox l (mem_filter.1 hl).2) (fun μ hμ ↦ ?_) (fun l hl ↦ ?_)
    (fun μ hμ ↦ ?_) (fun l hl ↦ ?_)
  · -- The first `k` rows of the diagram of `μ` hold all of its `N` cells.
    simp only [mem_filter, mem_univ, true_and, YoungBox.grade_eq_sum, youngBoxOfPartition]
    exact sum_fin_rowLen_ofPartition (mem_filter.1 hμ).2.1
  · -- The diagram built from `l` has at most `k` rows, each of length at most `d`.
    simp only [mem_filter, mem_univ, true_and, card_parts_le_and_forall_le_iff,
      partitionOfYoungBox, ofPartition_toPartition]
    refine ⟨colLen_zero_ofRowLensFin_le _ _, ?_⟩
    rcases k with _ | k
    · rw [rowLen_ofRowLensFin_eq_zero_of_le _ _ le_rfl]
      exact Nat.zero_le d
    · exact Nat.lt_succ_iff.1 ((rowLen_ofRowLensFin _ _ 0).trans_lt (l.val 0).isLt)
  · -- Reading off the first `k` rows of a diagram with at most `k` rows recovers it.
    apply ofPartition_injective
    simp only [youngBoxOfPartition, partitionOfYoungBox, ofPartition_toPartition]
    exact ofRowLensFin_rowLen _ ((card_parts_le_and_forall_le_iff μ).1 (mem_filter.1 hμ).2).1
  · exact Subtype.ext (funext fun r ↦ Fin.ext (by
      simp [youngBoxOfPartition, partitionOfYoungBox, ofPartition_toPartition]))

/-- **Partitions in a box and Gaussian polynomials**: for a natural number `N`,
`boxPartitionCount k d N` is the coefficient of `t ^ N` in the Gaussian polynomial `[k+d k]`. -/
theorem boxPartitionCount_natCast_eq_coeff_gaussianPoly (k d N : ℕ) :
    boxPartitionCount k d N = (gaussianPoly (k + d) k).coeff N := by
  rw [boxPartitionCount_natCast_eq_card_filter_grade,
    YoungBox.card_filter_grade_eq_coeff_gaussianPoly]

/-- **Symmetry of partitions in a box**: as many partitions of `N` fit in the box with `k` rows
and `d` columns as in the box with `d` rows and `k` columns. -/
theorem boxPartitionCount_comm (k d : ℕ) (N : ℤ) :
    boxPartitionCount k d N = boxPartitionCount d k N := by
  obtain hN | hN := lt_or_ge N 0
  · simp [hN]
  lift N to ℕ using hN
  rw [boxPartitionCount_natCast_eq_coeff_gaussianPoly,
    boxPartitionCount_natCast_eq_coeff_gaussianPoly, add_comm d k,
    ← gaussianPoly_symm (Nat.le_add_right k d), Nat.add_sub_cancel_left]

end YoungBox

section Weight

/-- Removing the zeros of a multiset and padding back to the same cardinality with zeros
recovers it. -/
private theorem filter_ne_zero_add_replicate (m : Multiset ℕ) :
    m.filter (· ≠ 0) + Multiset.replicate (m.card - (m.filter (· ≠ 0)).card) 0 = m := by
  have hcard := Multiset.card_add (m.filter (· ≠ 0)) (m.filter (¬ · ≠ 0))
  rw [Multiset.filter_add_not] at hcard
  conv_rhs => rw [← Multiset.filter_add_not (· ≠ 0) m]
  simp only [ne_eq, not_not, Multiset.filter_eq', Multiset.card_replicate] at hcard ⊢
  congr 2
  omega

/-- The exponent vector of `k` numbers in `[0, d]`: the parts of a partition with at most `k`
parts, padded with zeros. -/
private noncomputable def exponentOfPartition (k d : ℕ) {N : ℕ} (μ : N.Partition) :
    Fin (d + 1) →₀ ℕ :=
  Multiset.toFinsupp
    ((μ.parts + Multiset.replicate (k - μ.parts.card) 0).map (Fin.ofNat (d + 1)))

/-- The entries, with multiplicity, of the exponent vector of a partition fitting in the box are
its parts padded with zeros. -/
private theorem map_val_toMultiset_exponentOfPartition {k d N : ℕ} {μ : N.Partition}
    (hμ : ∀ i ∈ μ.parts, i ≤ d) :
    (Finsupp.toMultiset (exponentOfPartition k d μ)).map Fin.val =
      μ.parts + Multiset.replicate (k - μ.parts.card) 0 := by
  rw [exponentOfPartition, Multiset.toFinsupp_toMultiset, Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id (μ.parts + _)]
  refine Multiset.map_congr rfl fun i hi ↦ ?_
  have : i ≤ d := by
    rcases Multiset.mem_add.1 hi with hi | hi
    · exact hμ i hi
    · rw [Multiset.eq_of_mem_replicate hi]
      exact Nat.zero_le d
  simp [Nat.mod_eq_of_lt (Nat.lt_succ_of_le this)]

/-- The degree of an exponent vector `s : Fin (d + 1) →₀ ℕ` is the number of entries of its
multiset, and its weight `∑ i, i * s i` is their sum. -/
private theorem degree_and_weight_eq {d : ℕ} (s : Fin (d + 1) →₀ ℕ) :
    s.degree = ((Finsupp.toMultiset s).map Fin.val).card ∧
      Finsupp.weight (fun i : Fin (d + 1) ↦ (i : ℕ)) s =
        ((Finsupp.toMultiset s).map Fin.val).sum := by
  rw [Multiset.card_map, Finsupp.card_toMultiset_eq_degree, Finsupp.weight_apply,
    Finsupp.sum_map_toMultiset]
  exact ⟨rfl, rfl⟩

/-- An exponent vector of degree `k` and weight `N` is the exponent vector of the partition of
`N` formed by its nonzero entries. -/
private theorem exists_exponentOfPartition_eq {k d N : ℕ} {s : Fin (d + 1) →₀ ℕ}
    (hk : s.degree = k) (hN : Finsupp.weight (fun i : Fin (d + 1) ↦ (i : ℕ)) s = N) :
    ∃ μ : N.Partition, (μ.parts.card ≤ k ∧ ∀ i ∈ μ.parts, i ≤ d) ∧
      exponentOfPartition k d μ = s := by
  set m := (Finsupp.toMultiset s).map Fin.val with hm
  have hcard : m.card = k := (degree_and_weight_eq s).1.symm.trans hk
  have hle : ∀ i ∈ m, i ≤ d := fun i hi ↦ by
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hi
    exact Nat.lt_succ_iff.1 j.isLt
  let μ : N.Partition :=
    ⟨m.filter (· ≠ 0), fun hi ↦ Nat.pos_of_ne_zero (Multiset.mem_filter.1 hi).2, by
      conv_rhs => rw [← hN, (degree_and_weight_eq s).2, ← hm, ← filter_ne_zero_add_replicate m]
      simp⟩
  have hμ : μ.parts.card ≤ k ∧ ∀ i ∈ μ.parts, i ≤ d :=
    ⟨hcard ▸ Multiset.card_le_card (Multiset.filter_le _ m),
      fun i hi ↦ hle i (Multiset.mem_of_mem_filter hi)⟩
  refine ⟨μ, hμ, ?_⟩
  rw [← Finsupp.toMultiset_toFinsupp s,
    ← Finsupp.toMultiset_toFinsupp (exponentOfPartition k d μ)]
  congr 1
  apply Multiset.map_injective Fin.val_injective
  rw [map_val_toMultiset_exponentOfPartition hμ.2, ← hcard]
  exact filter_ne_zero_add_replicate m

/-- **Monomials of degree `k` in `d + 1` variables of weight `N`**: there are
`boxPartitionCount k d N` exponent vectors `s : Fin (d + 1) →₀ ℕ` of degree `k` with
`∑ i, i * s i = N`. Such a vector is a multiset of `k` numbers in `[0, d]`, whose nonzero entries
are the parts of a partition of `N` with at most `k` parts, each at most `d`. -/
theorem ncard_setOf_degree_eq_and_weight_eq (k d N : ℕ) :
    {s : Fin (d + 1) →₀ ℕ |
        s.degree = k ∧ Finsupp.weight (fun i : Fin (d + 1) ↦ (i : ℕ)) s = N}.ncard =
      boxPartitionCount k d N := by
  rw [boxPartitionCount_natCast, ← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun μ _ ↦ exponentOfPartition k d μ) (fun μ hμ ↦ ?_)
    (fun μ ν hμ hν h ↦ ?_) (fun s hs ↦ ?_)
  · -- The padded parts are `k` numbers summing to `N`.
    obtain ⟨hk, hd⟩ := (mem_filter.1 hμ).2
    have hval := map_val_toMultiset_exponentOfPartition (k := k) hd
    rw [Set.mem_ofPred_eq, (degree_and_weight_eq _).1, (degree_and_weight_eq _).2, hval,
      Multiset.card_add, Multiset.card_replicate, Multiset.sum_add, μ.parts_sum]
    simp only [Multiset.sum_replicate, smul_zero, add_zero, and_true]
    omega
  · -- The parts are the nonzero entries of the exponent vector.
    have hμ' := map_val_toMultiset_exponentOfPartition (k := k) (mem_filter.1 hμ).2.2
    rw [h, map_val_toMultiset_exponentOfPartition (mem_filter.1 hν).2.2] at hμ'
    have hpad (a : ℕ) : (Multiset.replicate a 0 : Multiset ℕ).filter (· ≠ 0) = 0 :=
      Multiset.filter_eq_nil.2 fun x hx ↦ by simp [Multiset.eq_of_mem_replicate hx]
    have hparts {n : ℕ} (ν : n.Partition) : ν.parts.filter (· ≠ 0) = ν.parts :=
      Multiset.filter_eq_self.2 fun _ hi ↦ (ν.parts_pos hi).ne'
    have := congrArg (Multiset.filter (· ≠ 0)) hμ'
    simp only [Multiset.filter_add, hpad, hparts, add_zero] at this
    exact Nat.Partition.ext this.symm
  · obtain ⟨μ, hμ, rfl⟩ := exists_exponentOfPartition_eq hs.1 hs.2
    exact ⟨μ, by simpa using hμ, rfl⟩

end Weight

end TauCeti
