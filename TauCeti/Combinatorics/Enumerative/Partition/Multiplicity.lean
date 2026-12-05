/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Finsupp.Multiset

/-!
# Partitions of all numbers as multiplicity vectors

A partition is determined by its parts, and its parts are positive, so a partition of some number
is the same as a finitely supported function `ℕ →₀ ℕ` recording, at `r`, how many parts equal
`r + 1`. This file packages that bijection as an equivalence between `Σ n, n.Partition` and
`ℕ →₀ ℕ`. Under it a monomial `∏ X_r ^ (s r)` in countably many variables, the variable `X_r`
standing for an object of degree `r + 1`, corresponds to the partition with `s r` parts equal to
`r + 1` (`TauCeti.prod_sigmaPartitionEquivFinsupp`). This is how a free commutative algebra on
generators of degrees `1, 2, 3, …` gets a basis indexed by partitions.

## Main definitions

* `TauCeti.sigmaPartitionEquivFinsupp`: the equivalence `(Σ n, n.Partition) ≃ (ℕ →₀ ℕ)` sending a
  partition to the multiplicities of its parts, shifted down by one.

## Main results

* `TauCeti.sigmaPartition_ext`: partitions of possibly different numbers with the same parts are
  equal in `Σ n, n.Partition`.
* `TauCeti.sigmaPartitionEquivFinsupp_apply`, `TauCeti.parts_sigmaPartitionEquivFinsupp_symm`: the
  two directions of the equivalence.
* `TauCeti.prod_sigmaPartitionEquivFinsupp`: the monomial with exponents the multiplicity vector of
  `μ`, in values `g (r + 1)`, is the product of the values of `g` at the parts of `μ`.
-/

public section

namespace TauCeti

/-- **Partitions with the same parts are equal**, even as partitions of a priori different numbers:
the number partitioned is the sum of the parts. -/
@[ext]
theorem sigmaPartition_ext {μ ν : Σ n, Nat.Partition n} (h : μ.2.parts = ν.2.parts) : μ = ν := by
  obtain ⟨n, μ⟩ := μ
  obtain ⟨m, ν⟩ := ν
  obtain rfl : n = m := μ.parts_sum.symm.trans (h ▸ ν.parts_sum)
  obtain rfl : μ = ν := Nat.Partition.ext h
  rfl

/-- Subtracting one from each part of a partition and adding it back recovers the parts. -/
private theorem map_add_one_map_sub_one_parts {n : ℕ} (μ : n.Partition) :
    (μ.parts.map (· - 1)).map (· + 1) = μ.parts := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id μ.parts]
  exact Multiset.map_congr rfl fun i hi => Nat.sub_add_cancel (μ.parts_pos hi)

/-- **Partitions of all numbers as multiplicity vectors**: a partition `μ` corresponds to the
finitely supported function whose value at `r` is the number of parts of `μ` equal to `r + 1`
(`TauCeti.sigmaPartitionEquivFinsupp_apply`). Conversely `s : ℕ →₀ ℕ` gives the partition with
`s r` parts equal to `r + 1` for every `r` (`TauCeti.parts_sigmaPartitionEquivFinsupp_symm`). -/
def sigmaPartitionEquivFinsupp : (Σ n, Nat.Partition n) ≃ (ℕ →₀ ℕ) where
  toFun μ := Multiset.toFinsupp (μ.2.parts.map (· - 1))
  invFun s := ⟨_, Nat.Partition.ofMultiset ((Finsupp.toMultiset s).map (· + 1))⟩
  left_inv μ := sigmaPartition_ext <| by
    simp only [Nat.Partition.ofMultiset_parts, Multiset.toFinsupp_toMultiset,
      map_add_one_map_sub_one_parts, Multiset.filter_eq_self]
    exact fun i hi => (μ.2.parts_pos hi).ne'
  right_inv s := by
    simp [Multiset.filter_eq_self.mpr, Multiset.map_map]

/-- The parts of the partition with multiplicity vector `s` are the numbers `r + 1`, each repeated
`s r` times. -/
@[simp]
theorem parts_sigmaPartitionEquivFinsupp_symm (s : ℕ →₀ ℕ) :
    (sigmaPartitionEquivFinsupp.symm s).2.parts = (Finsupp.toMultiset s).map (· + 1) := by
  simp [sigmaPartitionEquivFinsupp, Multiset.filter_eq_self.mpr]

/-- The multiplicity vector of a partition `μ` takes at `r` the number of parts of `μ` equal to
`r + 1`. -/
@[simp]
theorem sigmaPartitionEquivFinsupp_apply (μ : Σ n, Nat.Partition n) (r : ℕ) :
    sigmaPartitionEquivFinsupp μ r = μ.2.parts.count (r + 1) := by
  conv_rhs => rw [← sigmaPartitionEquivFinsupp.symm_apply_apply μ,
    parts_sigmaPartitionEquivFinsupp_symm]
  rw [Multiset.count_map_eq_count' _ _ (add_left_injective 1), Finsupp.count_toMultiset]

/-- **The monomial of a multiplicity vector**: in a commutative monoid, raising `g (r + 1)` to the
number of parts of `μ` equal to `r + 1`, and multiplying over all `r`, gives the product of the
values of `g` at the parts of `μ`. -/
theorem prod_sigmaPartitionEquivFinsupp {M : Type*} [CommMonoid M] (g : ℕ → M)
    (μ : Σ n, Nat.Partition n) :
    (sigmaPartitionEquivFinsupp μ).prod (fun r k => g (r + 1) ^ k) = (μ.2.parts.map g).prod := by
  conv_rhs => rw [← sigmaPartitionEquivFinsupp.symm_apply_apply μ,
    parts_sigmaPartitionEquivFinsupp_symm, Multiset.map_map, Finsupp.toMultiset_map,
    Finsupp.prod_toMultiset, Finsupp.prod_mapDomain_index (fun _ => pow_zero _)
      fun _ _ _ => pow_add _ _ _]
  simp only [Function.comp_apply]

end TauCeti
