/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Algebra.Ring.QPochhammer.Basic
import TauCeti.Algebra.BigOperators.Finset.LayerCake
import TauCeti.Algebra.Module.Torsion.CyclicPower.Card
import TauCeti.Algebra.Module.Torsion.CyclicPower.InjectionCount
import TauCeti.Algebra.Order.BigOperators.Sum.Min
import TauCeti.RingTheory.Ideal.Quotient.Regular

/-!
# Counting automorphisms of a finite sum of cyclic modules `R ⧸ (f ^ e)`

Let `f` be a nonzerodivisor of a commutative ring `R` generating a maximal ideal with finite residue
field `R ⧸ (f)`, of cardinality `Q`. Over a principal ideal domain `R`, with `f` irreducible, every
finite `f`-primary module is a sum `M = ∏ i, R ⧸ (f ^ e i)`. This file counts the automorphisms of
`M`. For `R = ℤ` they are the automorphisms of a finite abelian `p`-group, and for `R = K[X]`, with
`K` a finite field, the invertible matrices commuting with a given matrix whose characteristic
polynomial is a power of the irreducible polynomial `f`.

Write `mₖ` for the number of exponents equal to `k`, `hₖ = ∑ i, min k (e i)`, and `λ'ₖ` for the
number of exponents at least `k`, so that `λ'` is the conjugate of the partition formed by the
nonzero exponents. Then
`|Aut M| = ∏ₖ ∏_{j = 1}^{mₖ} (Q ^ hₖ - Q ^ (hₖ - j)) = Q ^ (∑ₖ λ'ₖ ^ 2) * ∏ₖ (Q⁻¹; Q⁻¹)_{mₖ}`,
where `(q; q)_m = (1 - q) (1 - q ^ 2) ⋯ (1 - q ^ m)`. For example `e = (2, 1)` gives
`(Q ^ 2 - Q) (Q ^ 3 - Q ^ 2) = Q ^ 5 (1 - Q⁻¹) ^ 2`.

## Main results

* `TauCeti.natCard_linearEquiv_pi_quotient_span_singleton_pow`: the first form, in `ℕ`.
* `TauCeti.natCard_linearEquiv_pi_quotient_span_singleton_pow_eq_pow_mul_prod_qPochhammer`: the
  second form, in any field in which `Q` is nonzero.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Theorem 1.10.7.
* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Chapter II, (1.6).
* C. J. Hillar, D. L. Rhea, *Automorphisms of finite abelian groups*, Amer. Math. Monthly 114
  (2007), Theorem 4.1, for the case `R = ℤ`.
* C. Defant, https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa (Apache-2.0), directory
  `EnumerativeCombinatorics/FiniteFieldMatrix`: earlier formalizations of the two forms of
  the count for `R = K[X]` are `EnumerativeCombinatorics.centralizerCount_eq_prod` and
  `EnumerativeCombinatorics.inv_centralizerCount_eq` in `CentralizerCount.lean`, deduced as here
  from a count of injective linear maps, in `InjectiveLinearMapCount.lean`.
-/

public section

open Finset Function

namespace TauCeti

variable {R ι : Type*} [CommRing R] {f : R} [Fintype ι]

/-- **Automorphism count of a finite sum of cyclic modules.** Let `f` be a nonzerodivisor generating
a maximal ideal of `R` with `R ⧸ (f)` of finite cardinality `Q`. For a finite family of exponents
`e i ≤ N`, the module `∏ i, R ⧸ (f ^ e i)` has
`∏_{k = 1}^N ∏_{j = 1}^{mₖ} (Q ^ hₖ - Q ^ (hₖ - j))` automorphisms, where `mₖ` is the number of
exponents equal to `k` and `hₖ = ∑ i, min k (e i)`. -/
theorem natCard_linearEquiv_pi_quotient_span_singleton_pow (hf : f ∈ nonZeroDivisors R)
    [(Ideal.span {f}).IsMaximal] [Finite (R ⧸ Ideal.span {f})] (e : ι → ℕ) {N : ℕ}
    (hN : ∀ i, e i ≤ N) :
    Nat.card ((∀ i, R ⧸ Ideal.span {f ^ e i}) ≃ₗ[R] ∀ i, R ⧸ Ideal.span {f ^ e i}) =
      ∏ k ∈ range N, ∏ j ∈ range #{i | e i = k + 1},
        (Nat.card (R ⧸ Ideal.span {f}) ^ (∑ i, min (k + 1) (e i)) -
          Nat.card (R ⧸ Ideal.span {f}) ^ (∑ i, min (k + 1) (e i) - (j + 1))) := by
  have hfin (i : ι) : Finite (R ⧸ Ideal.span {f ^ e i}) := Nat.finite_of_card_ne_zero <| by
    rw [Ideal.natCard_quotient_span_singleton_pow hf]
    exact pow_ne_zero _ Nat.card_pos.ne'
  -- An injective endomorphism of a finite module is an automorphism.
  let E : ((∀ i, R ⧸ Ideal.span {f ^ e i}) ≃ₗ[R] ∀ i, R ⧸ Ideal.span {f ^ e i}) ≃
      {φ : (∀ i, R ⧸ Ideal.span {f ^ e i}) →ₗ[R] ∀ i, R ⧸ Ideal.span {f ^ e i} // Injective φ} :=
    { toFun := fun φ ↦ ⟨φ, φ.injective⟩
      invFun := fun φ ↦ .ofBijective φ.val (Finite.injective_iff_bijective.1 φ.property)
      left_inv := fun _ ↦ LinearEquiv.ext fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ rfl }
  rw [Nat.card_congr E, natCard_injective_pi_quotient_span_singleton_pow hf e hN]
  refine prod_congr rfl fun k _ ↦ ?_
  simp only [Submodule.natCard_torsionBy_pi_quotient_span_singleton_pow hf, ← pow_add]
  rw [← prod_range_reflect]
  refine prod_congr rfl fun j hj ↦ ?_
  have hle : #{i | k < e i} = #{i | k + 1 < e i} + #{i | e i = k + 1} := by
    classical
    rw [← card_union_of_disjoint (disjoint_filter.2 fun i _ h h' ↦ h.ne' h'), ← filter_or]
    congr! 2 with i
    omega
  have hsum := sum_min_add_one univ e k
  rw [mem_range] at hj
  congr 2
  omega

/-- **Automorphism count in terms of the conjugate partition.** Let `f` be a nonzerodivisor
generating a maximal ideal of `R`, and let `Q` be the cardinality of `R ⧸ (f)`. For a finite family
of exponents `e i ≤ N`, the module `∏ i, R ⧸ (f ^ e i)` has
`Q ^ (∑_{k = 1}^N λ'ₖ ^ 2) * ∏_{k = 1}^N (Q⁻¹; Q⁻¹)_{mₖ}` automorphisms, where `λ'ₖ` is the number
of exponents at least `k`, `mₖ` the number of exponents equal to `k`, and
`(q; q)_m = (1 - q) (1 - q ^ 2) ⋯ (1 - q ^ m)`. The identity holds in every field in which `Q` is
nonzero; this hypothesis implies that `R ⧸ (f)` is finite, as `Nat.card` of an infinite type is
`0`. -/
theorem natCard_linearEquiv_pi_quotient_span_singleton_pow_eq_pow_mul_prod_qPochhammer
    (hf : f ∈ nonZeroDivisors R) [(Ideal.span {f}).IsMaximal]
    {K : Type*} [Field K] (hK : (Nat.card (R ⧸ Ideal.span {f}) : K) ≠ 0) (e : ι → ℕ) {N : ℕ}
    (hN : ∀ i, e i ≤ N) :
    (Nat.card ((∀ i, R ⧸ Ideal.span {f ^ e i}) ≃ₗ[R] ∀ i, R ⧸ Ideal.span {f ^ e i}) : K) =
      (Nat.card (R ⧸ Ideal.span {f}) : K) ^ (∑ k ∈ range N, #{i | k < e i} ^ 2) *
        ∏ k ∈ range N, qPochhammer (Nat.card (R ⧸ Ideal.span {f}) : K)⁻¹
          (Nat.card (R ⧸ Ideal.span {f}) : K)⁻¹ #{i | e i = k + 1} := by
  have : Finite (R ⧸ Ideal.span {f}) :=
    Nat.finite_of_card_ne_zero fun h ↦ hK (by rw [h, Nat.cast_zero])
  rw [natCard_linearEquiv_pi_quotient_span_singleton_pow hf e hN]
  have hQ : 0 < Nat.card (R ⧸ Ideal.span {f}) := Nat.card_pos
  generalize Nat.card (R ⧸ Ideal.span {f}) = Q at hK hQ ⊢
  -- The `j`-th factor of the block of `k + 1` is `Q ^ h * (1 - Q⁻¹ ^ (j + 1))`.
  have key (k : ℕ) : ((∏ j ∈ range #{i | e i = k + 1}, (Q ^ (∑ i, min (k + 1) (e i)) -
        Q ^ (∑ i, min (k + 1) (e i) - (j + 1))) : ℕ) : K) =
      (Q : K) ^ (#{i | e i = k + 1} * ∑ i, min (k + 1) (e i)) *
        qPochhammer (Q : K)⁻¹ (Q : K)⁻¹ #{i | e i = k + 1} := by
    calc _ = ∏ j ∈ range #{i | e i = k + 1},
          (Q : K) ^ (∑ i, min (k + 1) (e i)) * (1 - (Q : K)⁻¹ ^ (j + 1)) := by
          rw [Nat.cast_prod]
          refine prod_congr rfl fun j hj ↦ ?_
          have hle : j + 1 ≤ ∑ i, min (k + 1) (e i) := by
            have hsum := sum_min_add_one univ e k
            have hsub : #{i | e i = k + 1} ≤ #{i | k < e i} :=
              card_le_card (monotone_filter_right _ fun i _ hi ↦ by omega)
            rw [mem_range] at hj
            omega
          rw [Nat.cast_sub (Nat.pow_le_pow_right hQ (Nat.sub_le _ _))]
          push_cast
          rw [pow_sub₀ _ hK hle]
          ring
      _ = _ := by rw [← pow_card_mul_prod, card_range, qPochhammer_self, ← pow_mul']
  -- Both exponents are the sum of the pairwise minima of the exponents.
  have hexp : ∑ k ∈ range N, #{i | e i = k + 1} * ∑ i, min (k + 1) (e i) =
      ∑ k ∈ range N, #{i | k < e i} ^ 2 := by
    rw [← sum_sum_min_eq_sum_sq_card_filter univ e N fun i _ ↦ hN i,
      ← sum_fiberwise_of_maps_to (t := range (N + 1)) (g := e)
        (fun i _ ↦ mem_range_succ_iff.2 (hN i)), sum_range_succ']
    have h0 : ∑ i with e i = 0, ∑ j, min (e i) (e j) = 0 :=
      sum_eq_zero fun i hi ↦ by simp [(mem_filter.1 hi).2]
    rw [h0, add_zero]
    refine sum_congr rfl fun k _ ↦ ?_
    exact (sum_const_nat fun i hi ↦ by rw [(mem_filter.1 hi).2]).symm
  rw [Nat.cast_prod, prod_congr rfl fun k _ ↦ key k, prod_mul_distrib, prod_pow_eq_pow_sum, hexp]

end TauCeti
