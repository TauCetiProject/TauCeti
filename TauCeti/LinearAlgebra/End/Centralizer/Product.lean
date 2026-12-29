/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import TauCeti.Algebra.Ring.QPochhammer.Basic
public import TauCeti.LinearAlgebra.End.Centralizer.Count
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Algebra.Module.Torsion.CyclicPower.AutCount
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
import TauCeti.Data.Fintype.Fiber.Basic
import TauCeti.Data.Multiset.Fintype

/-!
# Product formulas for primary centralizer orders

For a monic irreducible polynomial `f` over a field with `q` elements, put `Q = q ^ deg f`.
The contribution `f.centralizerCount μ` to a matrix centralizer order counts automorphisms
of the primary module with block sizes given by the parts of `μ`. The two formulas below
evaluate this factor directly from the partition, including repeated parts.

* `TauCeti.Polynomial.MonicIrreducible.centralizerCount_eq_prod` gives the natural number
  product in terms of the numbers of boxes in the first `i` columns.
* `TauCeti.Polynomial.MonicIrreducible.centralizerCount_eq_pow_mul_prod_qPochhammer`
  separates a power of `Q` from the factors depending on the part multiplicities, as used
  in the cycle index.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, second edition, Theorem 1.10.7.
* J. Fulman, *Random matrix theory over finite fields*, §2.1.
* Statement reference for the natural number product: AxiomMath/EnumerativeCombinatorics,
  `FiniteFieldMatrix/CentralizerCount.lean`, commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`.
  Here both proofs specialize the cyclic module counts in
  `TauCeti.Algebra.Module.Torsion.CyclicPower.AutCount`.
-/

public section

open Finset Module Polynomial

namespace TauCeti.Polynomial.MonicIrreducible

variable {F : Type*} [Field F]

/-- **Primary centralizer order** (Stanley, Theorem 1.10.7). If `hᵢ` counts boxes in the
first `i` columns and `mᵢ` counts parts equal to `i`, the contribution of block size `i` is
the product of `Q ^ hᵢ - Q ^ (hᵢ - j)` for `1 ≤ j ≤ mᵢ`, where `Q = q ^ deg f`. -/
theorem centralizerCount_eq_prod [Finite F] (f : MonicIrreducible F)
    (μ : Σ m : ℕ, m.Partition) :
    f.centralizerCount μ =
      ∏ i ∈ Icc 1 μ.1, ∏ j ∈ Icc 1 (μ.2.parts.count i),
        (Nat.card F ^ ((∑ l ∈ Icc 1 i, (μ.2.parts.filter (l ≤ ·)).card) * f.val.natDegree) -
          Nat.card F ^ ((∑ l ∈ Icc 1 i, (μ.2.parts.filter (l ≤ ·)).card - j) *
            f.val.natDegree)) := by
  have : (Ideal.span {f.val}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible f.property.2
  have := f.property.1.finite_quotient
  have : Finite (F[X] ⧸ Ideal.span {f.val}) := Module.finite_of_finite F
  have hQ : Nat.card (F[X] ⧸ Ideal.span {f.val}) = Nat.card F ^ f.val.natDegree := by
    rw [Module.natCard_eq_pow_finrank (K := F), finrank_quotient_span_eq_natDegree]
  have hcol := fun k : ℕ ↦ μ.2.parts.card_filter_univ_coe (k < ·)
  rw [f.centralizerCount_eq_natCard_linearEquiv_pi μ _ (Multiset.map_univ_coe _)]
  rw [natCard_linearEquiv_pi_quotient_span_singleton_pow
      (mem_nonZeroDivisors_of_ne_zero f.property.1.ne_zero) _
      (N := μ.1) (fun _ ↦ μ.2.le_of_mem_parts Multiset.coe_mem), hQ]
  simp only [prod_Icc_one_eq_prod_range, sum_Icc_one_eq_sum_range, Nat.succ_le_iff,
    sum_min_eq_sum_range_card_filter_lt, hcol, ← Function.occCount_eq_card_filter,
    Function.occCount_multiset_coe, ← pow_mul']

/-- **Primary centralizer order in terms of the conjugate partition.** In any field where
`q` is nonzero, the order is `Q ^ (∑ᵢ (μ'ᵢ)²)` times the product of `(Q⁻¹; Q⁻¹)_{mᵢ}`
over the part sizes, with `Q = q ^ deg f`. -/
theorem centralizerCount_eq_pow_mul_prod_qPochhammer (f : MonicIrreducible F)
    (μ : Σ m : ℕ, m.Partition) {K : Type*} [Field K] (hq : (Nat.card F : K) ≠ 0) :
    (f.centralizerCount μ : K) =
      ((Nat.card F : K) ^ f.val.natDegree) ^ (μ.2.conjugate.parts.map (· ^ 2)).sum *
        ∏ i ∈ Icc 1 μ.1, qPochhammer ((Nat.card F : K) ^ f.val.natDegree)⁻¹
          ((Nat.card F : K) ^ f.val.natDegree)⁻¹ (μ.2.parts.count i) := by
  have : (Ideal.span {f.val}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible f.property.2
  have := f.property.1.finite_quotient
  have hQ : Nat.card (F[X] ⧸ Ideal.span {f.val}) = Nat.card F ^ f.val.natDegree := by
    rw [Module.natCard_eq_pow_finrank (K := F), finrank_quotient_span_eq_natDegree]
  have hcol := fun k : ℕ ↦ μ.2.parts.card_filter_univ_coe (k < ·)
  rw [f.centralizerCount_eq_natCard_linearEquiv_pi μ _ (Multiset.map_univ_coe _)]
  rw [natCard_linearEquiv_pi_quotient_span_singleton_pow_eq_pow_mul_prod_qPochhammer
      (mem_nonZeroDivisors_of_ne_zero f.property.1.ne_zero)
      (by rw [hQ, Nat.cast_pow]; exact pow_ne_zero _ hq) _
      (N := μ.1) (fun _ ↦ μ.2.le_of_mem_parts Multiset.coe_mem)]
  rw [hQ, Nat.cast_pow, μ.2.sum_map_conjugate_parts (· ^ 2) (by simp)
    (fun _ ↦ μ.2.le_of_mem_parts), prod_Icc_one_eq_prod_range]
  simp only [hcol, ← Function.occCount_eq_card_filter, Function.occCount_multiset_coe]

end TauCeti.Polynomial.MonicIrreducible
