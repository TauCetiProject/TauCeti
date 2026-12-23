/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Partition.Multiplicity
public import Mathlib.Data.Fin.Embedding

/-!
# Multiplicity vectors for partitions with bounded parts

Restricting `TauCeti.sigmaPartitionEquivFinsupp` to parts at most `d` gives exponent vectors
on `Fin d`. This indexes the monomials in generators of degrees `1, …, d`, such as the elementary
symmetric polynomials in `d` variables, by partitions of all sizes.
-/

public section

namespace TauCeti

/-- A partition has all parts at most `d` precisely when its shifted multiplicity vector
is the extension by zero of a vector on `Fin d`. -/
theorem sigmaPartitionEquivFinsupp_mem_range_embDomain_iff (d : ℕ)
    (μ : Σ n, Nat.Partition n) :
    sigmaPartitionEquivFinsupp μ ∈ Set.range (Finsupp.embDomain (Fin.valEmbedding (n := d))) ↔
      ∀ i ∈ μ.2.parts, i ≤ d := by
  rw [Finsupp.mem_range_embDomain_iff]
  have hmem (r : ℕ) : r ∈ (sigmaPartitionEquivFinsupp μ).support ↔ r + 1 ∈ μ.2.parts := by
    rw [Finsupp.mem_support_iff, sigmaPartitionEquivFinsupp_apply, ← Nat.pos_iff_ne_zero,
      Multiset.count_pos]
  constructor
  · intro h i hi
    obtain _ | i := i
    · exact Nat.zero_le _
    obtain ⟨j, rfl⟩ := h ((hmem i).mpr hi)
    exact j.isLt
  · intro h r hr
    exact ⟨⟨r, h _ ((hmem r).mp hr)⟩, rfl⟩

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

/-- Evaluating the monomial of the finite multiplicity vector at `g 1, …, g d` gives
the product of `g` over the parts. -/
theorem prod_boundedSigmaPartitionEquivFinsupp {M : Type*} [CommMonoid M] (g : ℕ → M)
    (μ : {μ : Σ n, Nat.Partition n // ∀ i ∈ μ.2.parts, i ≤ d}) :
    (boundedSigmaPartitionEquivFinsupp d μ).prod (fun r k => g (r + 1) ^ k) =
      (μ.val.2.parts.map g).prod := by
  rw [← prod_sigmaPartitionEquivFinsupp g μ.val, ← embDomain_boundedSigmaPartitionEquivFinsupp,
    Finsupp.prod_embDomain]
  simp

end TauCeti
