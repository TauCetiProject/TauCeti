/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Finsupp.Multiset
public import TauCeti.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Partitions as multiplicity vectors

A partition is determined by its parts, and its parts are positive, so a partition of some number
is the same as a finitely supported function `ℕ →₀ ℕ` recording, at `r`, how many parts equal
`r + 1`. This file packages that bijection as an equivalence between `Σ n, n.Partition` and
`ℕ →₀ ℕ`. Under it a monomial `∏ X_r ^ (s r)` in countably many variables, the variable `X_r`
standing for an object of degree `r + 1`, corresponds to the partition with `s r` parts equal to
`r + 1` (`TauCeti.prod_sigmaPartitionEquivFinsupp`). This is how a free commutative algebra on
generators of degrees `1, 2, 3, …` gets a basis indexed by partitions.

For a fixed `n`, the parts of a partition of `n` are at most `n`, so its multiplicity vector lives
on `Fin n`, and the vectors `d : Fin n → ℕ` that occur are those with `∑ j, (j + 1) * d j = n`
(`TauCeti.partitionEquivMultiplicity`). This is the form used to count objects of a fixed total
size.

## Main definitions

* `TauCeti.sigmaPartitionEquivFinsupp`: the equivalence `(Σ n, n.Partition) ≃ (ℕ →₀ ℕ)` sending a
  partition to the multiplicities of its parts, shifted down by one.
* `TauCeti.boundedSigmaPartitionEquivFinsupp` restricts this correspondence to partitions with
  parts at most `d` and multiplicity vectors on `Fin d`.
* `TauCeti.partitionEquivMultiplicity`: the partitions of a fixed `n` correspond to the
  multiplicity vectors `d : Fin n → ℕ` with `∑ j, (j + 1) * d j = n`.

## Main results

* `TauCeti.sigmaPartitionEquivFinsupp_apply`, `TauCeti.parts_sigmaPartitionEquivFinsupp_symm`: the
  two directions of the equivalence.
* `TauCeti.prod_sigmaPartitionEquivFinsupp`: the monomial with exponents the multiplicity vector of
  `μ`, in values `g (r + 1)`, is the product of the values of `g` at the parts of `μ`.
* `TauCeti.card_parts_partitionEquivMultiplicity_symm`: the number of parts of a partition is the
  sum of its multiplicities.
-/

public section

namespace TauCeti

/-- **Partitions of all numbers as multiplicity vectors**: a partition `μ` corresponds to the
finitely supported function whose value at `r` is the number of parts of `μ` equal to `r + 1`
(`TauCeti.sigmaPartitionEquivFinsupp_apply`). Conversely `s : ℕ →₀ ℕ` gives the partition with
`s r` parts equal to `r + 1` for every `r` (`TauCeti.parts_sigmaPartitionEquivFinsupp_symm`). -/
def sigmaPartitionEquivFinsupp : (Σ n, Nat.Partition n) ≃ (ℕ →₀ ℕ) where
  toFun μ := Multiset.toFinsupp (μ.2.parts.map (· - 1))
  invFun s := ⟨_, Nat.Partition.ofMultiset ((Finsupp.toMultiset s).map (· + 1))⟩
  left_inv μ := sigmaPartition_ext <| by
    simp only [Nat.Partition.ofMultiset_parts, Multiset.toFinsupp_toMultiset,
      Nat.Partition.map_add_one_map_sub_one_parts, Multiset.filter_eq_self]
    exact fun i hi => (μ.2.parts_pos hi).ne'
  right_inv s := by
    simp [Multiset.filter_eq_self.mpr, Multiset.map_map]

/-- The parts of the partition with multiplicity vector `s` are the numbers `r + 1`, each repeated
`s r` times. -/
@[simp]
theorem parts_sigmaPartitionEquivFinsupp_symm (s : ℕ →₀ ℕ) :
    (sigmaPartitionEquivFinsupp.symm s).2.parts = (Finsupp.toMultiset s).map (· + 1) := by
  simp [sigmaPartitionEquivFinsupp, Multiset.filter_eq_self.mpr]

/-- The size of the partition with multiplicity vector `d` is ∑ r, (r + 1) * d r. -/
@[simp]
theorem fst_sigmaPartitionEquivFinsupp_symm (d : ℕ →₀ ℕ) :
    (sigmaPartitionEquivFinsupp.symm d).1 = Finsupp.weight (· + 1) d := by
  rw [← (sigmaPartitionEquivFinsupp.symm d).2.parts_sum,
    parts_sigmaPartitionEquivFinsupp_symm, Finsupp.sum_map_toMultiset, Finsupp.weight_apply]

/-- The size of a partition is the weight of its multiplicity vector, the multiplicity of `r + 1`
being weighted by `r + 1`. -/
theorem weight_sigmaPartitionEquivFinsupp (μ : Σ n, Nat.Partition n) :
    Finsupp.weight (· + 1) (sigmaPartitionEquivFinsupp μ) = μ.1 := by
  rw [← fst_sigmaPartitionEquivFinsupp_symm, Equiv.symm_apply_apply]

/-- The multiplicity vector of a partition vanishes exactly when the partition is the empty
partition, of size `0`. -/
@[simp]
theorem sigmaPartitionEquivFinsupp_eq_zero_iff {μ : Σ n, Nat.Partition n} :
    sigmaPartitionEquivFinsupp μ = 0 ↔ μ.1 = 0 := by
  have := Finsupp.nonTorsionWeight_of ℕ (fun i : ℕ ↦ i + 1) Nat.succ_ne_zero
  rw [← weight_sigmaPartitionEquivFinsupp, Finsupp.weight_eq_zero_iff_eq_zero]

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
  obtain ⟨s, rfl⟩ := sigmaPartitionEquivFinsupp.symm.surjective μ
  rw [Equiv.apply_symm_apply, parts_sigmaPartitionEquivFinsupp_symm, Multiset.map_map,
    Finsupp.prod_map_toMultiset]
  simp only [Function.comp_apply]

/-! ### Partitions with bounded parts -/

/-- A partition has all parts at most `d` precisely when its shifted multiplicity vector
is the extension by zero of a vector on `Fin d`. -/
theorem sigmaPartitionEquivFinsupp_mem_range_embDomain_iff (d : ℕ)
    (μ : Σ n, Nat.Partition n) :
    sigmaPartitionEquivFinsupp μ ∈ Set.range (Finsupp.embDomain (Fin.valEmbedding (n := d))) ↔
      ∀ i ∈ μ.2.parts, i ≤ d := by
  obtain ⟨s, rfl⟩ := sigmaPartitionEquivFinsupp.symm.surjective μ
  rw [Equiv.apply_symm_apply, Finsupp.mem_range_embDomain_iff,
    parts_sigmaPartitionEquivFinsupp_symm, Multiset.forall_mem_map_iff]
  simp only [Fin.valEmbedding_apply, Fin.range_val, Set.subset_def, Finset.mem_coe, Set.mem_Iio,
    Finsupp.mem_toMultiset, Nat.succ_le_iff]

/-- Partitions with parts at most `d` correspond to vectors on `Fin d` recording the
multiplicities of `1, …, d`. -/
noncomputable def boundedSigmaPartitionEquivFinsupp (d : ℕ) :
    {μ : Σ n, Nat.Partition n // ∀ i ∈ μ.2.parts, i ≤ d} ≃ (Fin d →₀ ℕ) :=
  (sigmaPartitionEquivFinsupp.subtypeEquiv fun μ =>
    (sigmaPartitionEquivFinsupp_mem_range_embDomain_iff d μ).symm).trans
      (Equiv.ofInjective _ (Finsupp.embDomain_injective Fin.valEmbedding)).symm

variable {d : ℕ}

/-- Extending the finite vector by zero recovers the full multiplicity vector. -/
@[simp]
theorem embDomain_boundedSigmaPartitionEquivFinsupp
    (μ : {μ : Σ n, Nat.Partition n // ∀ i ∈ μ.2.parts, i ≤ d}) :
    (boundedSigmaPartitionEquivFinsupp d μ).embDomain Fin.valEmbedding =
      sigmaPartitionEquivFinsupp μ.val := by
  rw [boundedSigmaPartitionEquivFinsupp, Equiv.trans_apply,
    Equiv.apply_ofInjective_symm (Finsupp.embDomain_injective Fin.valEmbedding)]
  simp

/-- Coordinate `r` counts parts equal to `r + 1`. -/
@[simp]
theorem boundedSigmaPartitionEquivFinsupp_apply
    (μ : {μ : Σ n, Nat.Partition n // ∀ i ∈ μ.2.parts, i ≤ d}) (r : Fin d) :
    boundedSigmaPartitionEquivFinsupp d μ r = μ.val.2.parts.count (r.val + 1) := by
  rw [← Finsupp.embDomain_apply_self Fin.valEmbedding,
    embDomain_boundedSigmaPartitionEquivFinsupp, sigmaPartitionEquivFinsupp_apply]
  simp

/-- The inverse equivalence forms the partition with `s r` copies of `r + 1` for each `r`. -/
@[simp]
theorem parts_boundedSigmaPartitionEquivFinsupp_symm (s : Fin d →₀ ℕ) :
    ((boundedSigmaPartitionEquivFinsupp d).symm s).val.2.parts =
      s.toMultiset.map (fun r => r.val + 1) := by
  have h := embDomain_boundedSigmaPartitionEquivFinsupp
    ((boundedSigmaPartitionEquivFinsupp d).symm s)
  rw [Equiv.apply_symm_apply] at h
  rw [← sigmaPartitionEquivFinsupp.symm_apply_apply
    ((boundedSigmaPartitionEquivFinsupp d).symm s).val,
    ← h, parts_sigmaPartitionEquivFinsupp_symm, Finsupp.embDomain_eq_mapDomain,
    ← Finsupp.toMultiset_map, Multiset.map_map]
  simp

/-- The size of the partition with multiplicity vector `s` is its weight for degrees
`1, …, d`. -/
@[simp]
theorem fst_boundedSigmaPartitionEquivFinsupp_symm (s : Fin d →₀ ℕ) :
    ((boundedSigmaPartitionEquivFinsupp d).symm s).val.1 =
      Finsupp.weight (fun r : Fin d => r.val + 1) s := by
  rw [← ((boundedSigmaPartitionEquivFinsupp d).symm s).val.2.parts_sum,
    parts_boundedSigmaPartitionEquivFinsupp_symm, Finsupp.sum_map_toMultiset, Finsupp.weight_apply]

/-- Evaluating the monomial of the finite multiplicity vector at `g 1, …, g d` gives
the product of `g` over the parts. -/
theorem prod_boundedSigmaPartitionEquivFinsupp {M : Type*} [CommMonoid M] (g : ℕ → M)
    (μ : {μ : Σ n, Nat.Partition n // ∀ i ∈ μ.2.parts, i ≤ d}) :
    (boundedSigmaPartitionEquivFinsupp d μ).prod (fun r k => g (r + 1) ^ k) =
      (μ.val.2.parts.map g).prod := by
  rw [← prod_sigmaPartitionEquivFinsupp g μ.val, ← embDomain_boundedSigmaPartitionEquivFinsupp,
    Finsupp.prod_embDomain]
  simp

/-! ### Partitions of a fixed number -/

/-- **The partitions of `n` as multiplicity vectors**: a partition `μ` of `n` corresponds to the
vector `d` on `Fin n` whose value at `j` is the number of parts of `μ` equal to `j + 1`. These are
the vectors with `∑ j, (j + 1) * d j = n`. -/
def partitionEquivMultiplicity (n : ℕ) :
    n.Partition ≃ {d : Fin n → ℕ // ∑ j, (j.val + 1) * d j = n} where
  toFun μ := ⟨fun j ↦ μ.parts.count (j.val + 1), by
    rw [Fin.sum_univ_eq_sum_range fun j ↦ (j + 1) * μ.parts.count (j + 1), Finset.range_eq_Ico,
      Finset.sum_Ico_add' (fun j ↦ j * μ.parts.count j), zero_add,
      Finset.Ico_add_one_right_eq_Icc, μ.sum_mul_count_parts]⟩
  invFun d :=
    { parts := ∑ j, Multiset.replicate (d.val j) (j.val + 1)
      parts_pos := by
        intro i hi
        obtain ⟨j, -, hj⟩ := Multiset.mem_sum.1 hi
        exact (Multiset.eq_of_mem_replicate hj).symm ▸ j.val.succ_pos
      parts_sum := by
        rw [Multiset.sum_sum]
        simpa [mul_comm] using d.property }
  left_inv μ := by
    refine Nat.Partition.ext (Nat.Partition.parts_eq_iff_count_succ.2 fun k ↦ ?_)
    rw [Multiset.count_sum']
    simp only [Multiset.count_replicate, Nat.add_right_cancel_iff]
    by_cases hk : k < n
    · rw [Finset.sum_eq_single_of_mem ⟨k, hk⟩ (Finset.mem_univ _) fun j _ hj ↦
        ite_eq_right fun h ↦ hj (Fin.ext h), ite_eq_left rfl]
    · rw [Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun h : j.val = k ↦ hk (h ▸ j.isLt), eq_comm,
        Multiset.count_eq_zero]
      exact fun h ↦ hk (μ.le_of_mem_parts h)
  right_inv d := Subtype.ext <| funext fun j ↦ by
    simp [Multiset.count_sum', Multiset.count_replicate, Fin.val_inj]

/-- The multiplicity vector of a partition `μ` takes at `j` the number of parts equal to `j + 1`. -/
@[simp]
theorem partitionEquivMultiplicity_apply {n : ℕ} (μ : n.Partition) (j : Fin n) :
    (partitionEquivMultiplicity n μ).val j = μ.parts.count (j.val + 1) :=
  (rfl)

/-- The partition with multiplicity vector `d` has `d j` parts equal to `j + 1` for each `j`. -/
@[simp]
theorem parts_partitionEquivMultiplicity_symm {n : ℕ}
    (d : {d : Fin n → ℕ // ∑ j, (j.val + 1) * d j = n}) :
    ((partitionEquivMultiplicity n).symm d).parts =
      ∑ j, Multiset.replicate (d.val j) (j.val + 1) :=
  (rfl)

/-- The number of parts of the partition with multiplicity vector `d` is the sum of the
multiplicities. -/
theorem card_parts_partitionEquivMultiplicity_symm {n : ℕ}
    (d : {d : Fin n → ℕ // ∑ j, (j.val + 1) * d j = n}) :
    ((partitionEquivMultiplicity n).symm d).parts.card = ∑ j, d.val j := by
  simp

end TauCeti
