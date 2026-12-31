/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.RingTheory.PowerSeries.PiTopology
import TauCeti.RingTheory.PowerSeries.WeightedFamily

/-!
# Generating functions of families of partitions

Let `ι` be a type whose elements have positive degrees `d i`, only finitely many of each degree. A
family of partitions `Φ : ι → Σ m, Nat.Partition m`, nonempty at finitely many `i`, has the size
`∑ i, |Φ i| * d i`. This file expands the product over `i` of the series
`∑ μ, c i μ * X ^ (|μ| * d i)`, the sum being over all partitions `μ`: the coefficient of `X ^ n` is
the sum of `∏ i, c i (Φ i)` over the families of size `n`.

Families of partitions indexed by the monic irreducible polynomials over a field describe the
similarity classes of matrices over that field, and there the expansion is the combinatorial half
of the cycle index theorem.

## Main results

* `TauCeti.Partition.finsum_mem_fst_mul_eq`: a sum over the partitions `μ` with `|μ| * d = m`.
* `TauCeti.Partition.hasProd_mk_sum_partition`: the expansion of the product.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2012,
  Section 1.10, proof of Theorem 1.10.4.
* The series are `cycleFactor`, and the expansion is adapted from `coeff_prod_cycleFactorTrunc`,
  `sum_image_orbitType_eq_sum_filter_piFinset` and `coeff_prod_cycleFactor`, in
  `EnumerativeCombinatorics/FiniteFieldMatrix/CycleIndicator.lean` of
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics)
  (Colin Defant, Apache-2.0), commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`.
-/

public section

open PowerSeries.WithPiTopology

namespace TauCeti.Partition

/-- For `d ≠ 0`, a sum over the partitions `μ` of any size with `|μ| * d = m` is the sum over the
partitions of `m / d` if `d` divides `m`, and it is empty otherwise. -/
theorem finsum_mem_fst_mul_eq {M : Type*} [AddCommMonoid M] {d : ℕ} (hd : d ≠ 0)
    (g : (Σ k, Nat.Partition k) → M) (m : ℕ) :
    ∑ᶠ μ ∈ {μ : Σ k, Nat.Partition k | μ.1 * d = m}, g μ =
      if d ∣ m then ∑ μ : (m / d).Partition, g ⟨_, μ⟩ else 0 := by
  split_ifs with h
  · have hset : {μ : Σ k, Nat.Partition k | μ.1 * d = m} = Set.range (Sigma.mk (m / d)) := by
      ext ⟨k, μ⟩
      simp [← Nat.eq_div_iff_mul_eq_left hd h, eq_comm]
    rw [hset, finsum_mem_range sigma_mk_injective, finsum_eq_sum_of_fintype]
  · refine finsum_mem_eq_zero_of_forall_eq_zero fun μ hμ ↦ (h ?_).elim
    exact hμ.out ▸ dvd_mul_left d μ.1

/-- **Expansion of a product of partition series.** Let the elements of `ι` have positive degrees
`d i`, only finitely many of them of degree at most `n` for each `n`, and let the coefficients
`c i μ` be `1` at the empty partition. Then the product over `i` of the series
`∑ μ, c i μ * X ^ (|μ| * d i)` converges in the coefficientwise topology, for every topology on the
coefficients, and the coefficient of `X ^ n` in the product is the sum of `∏ i, c i (Φ i)` over the
families of partitions `Φ`, nonempty at finitely many `i`, with `∑ i, |Φ i| * d i = n`. -/
theorem hasProd_mk_sum_partition {ι R : Type*} [CommSemiring R] [TopologicalSpace R] {d : ι → ℕ}
    (hd : ∀ i, d i ≠ 0) (hfin : ∀ n, {i | d i ≤ n}.Finite)
    {c : ι → (Σ k, Nat.Partition k) → R} (hc : ∀ i μ, μ.1 = 0 → c i μ = 1) :
    HasProd
      (fun i ↦ PowerSeries.mk fun m ↦
        if d i ∣ m then ∑ μ : (m / d i).Partition, c i ⟨_, μ⟩ else 0)
      (PowerSeries.mk fun n ↦
        ∑ᶠ Φ ∈ {Φ : ι → Σ k, Nat.Partition k |
            {i | (Φ i).1 ≠ 0}.Finite ∧ ∑ᶠ i, (Φ i).1 * d i = n},
          ∏ᶠ i, c i (Φ i)) := by
  have hzero (i : ι) (μ : Σ k, Nat.Partition k) : μ.1 * d i = 0 ↔ μ.1 = 0 := by simp [hd i]
  have h := PowerSeries.hasProd_mk_finsum_mem (w := fun i (μ : Σ k, Nat.Partition k) ↦ μ.1 * d i)
    (c := c) (fun i ↦ ⟨⟨0, default⟩, by simp, ?_⟩) (fun n ↦ ?_)
    fun i μ hμ ↦ hc i μ ((hzero i μ).1 hμ)
  · simpa only [finsum_mem_fst_mul_eq (hd _), ne_eq, hzero] using h
  · rintro ⟨k, μ⟩ hμ
    obtain rfl : k = 0 := (hzero i _).1 hμ
    rw [Subsingleton.elim μ default]
  · refine ((hfin n).sigma fun i _ ↦ (Set.finite_Iic n).sigma fun k _ ↦ Set.finite_univ).subset ?_
    rintro ⟨i, k, μ⟩ ⟨h0, hn⟩
    have hk : 0 < k := Nat.pos_of_ne_zero (left_ne_zero_of_mul h0)
    exact ⟨(Nat.le_mul_of_pos_left _ hk).trans hn,
      (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (hd i))).trans hn, Set.mem_univ _⟩

end TauCeti.Partition
