/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Laurent.Binomial

/-!
# Shift multiplicities of symmetric quantum binomials

The symmetric Laurent Gaussian coefficient `[n choose k]` is a sum of monomials indexed by
`k`-element subsets of `{0, …, n-1}`. The subset `s` contributes the shift
`2 * (∑ i ∈ s, i) - k * (n - 1)`, with subtraction in the integers. Consequently every Laurent
coefficient is a nonnegative integer, counting subsets with the prescribed shift, and there
are `n.choose k` summands counted with multiplicity.

This expansion turns the Laurent coefficients used in graded web decompositions into finite
families of grading shifts. It uses the existing symmetric quantum binomial, so its variable
is independent of any equivariant coefficient parameters.

The normalization is that of J. C. Jantzen, *Lectures on Quantum Groups*, Chapter 0.
-/

public section

noncomputable section

open Finset LaurentPolynomial

namespace TauCeti

/-- The symmetric Laurent quantum binomial is the sum of the shifts indexed by `k`-element
subsets of `range n`. All exponent arithmetic is in `ℤ`, including when `n = 0`. -/
theorem laurentQuantumBinomial_eq_sum_powersetCard (n k : ℕ) :
    laurentQuantumBinomial n k =
      ∑ s ∈ (range n).powersetCard k,
        T (2 * (∑ i ∈ s, (i : ℤ)) - (k : ℤ) * ((n : ℤ) - 1)) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      rw [laurentQuantumBinomial_zero_succ, powersetCard_eq_empty.mpr (by simp)]
      simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      -- Split the subsets according to whether they contain the new largest element.
      rw [laurentQuantumBinomial_succ_succ, ih, ih, range_add_one,
        powersetCard_succ_insert notMem_range_self, sum_union, sum_image]
      · rw [mul_sum, mul_sum, add_comm]
        congr 1
        · apply sum_congr rfl
          intro s _
          rw [← T_add]
          congr 1
          push_cast
          ring
        · apply sum_congr rfl
          intro s hs
          have hn : n ∉ s := notMem_mono (mem_powersetCard.mp hs).1 notMem_range_self
          rw [sum_insert hn, ← T_add]
          congr 1
          push_cast
          ring
      · intro s hs t ht hst
        have hn₁ : n ∉ s := notMem_mono (mem_powersetCard.mp hs).1 notMem_range_self
        have hn₂ : n ∉ t := notMem_mono (mem_powersetCard.mp ht).1 notMem_range_self
        exact (insert_right_inj hn₁ hn₂).mp hst
      · apply disjoint_left.mpr
        intro s hs hs'
        have hn : n ∉ s := notMem_mono (mem_powersetCard.mp hs).1 notMem_range_self
        obtain ⟨t, _, rfl⟩ := mem_image.mp hs'
        exact hn (mem_insert_self n t)

/-- The coefficient of a symmetric quantum binomial counts the subsets producing that shift.
This formula gives the multiplicity of each grading shift without any division. -/
theorem coeff_laurentQuantumBinomial_eq_card (n k : ℕ) (d : ℤ) :
    (laurentQuantumBinomial n k).coeff d =
      (((range n).powersetCard k).filter fun (s : Finset ℕ) ↦
        2 * (∑ i ∈ s, (i : ℤ)) - (k : ℤ) * ((n : ℤ) - 1) = d).card := by
  rw [laurentQuantumBinomial_eq_sum_powersetCard, AddMonoidAlgebra.coeff_sum]
  simp only [T_apply, Finsupp.finsetSum_apply]
  simp

/-- Symmetric Laurent quantum binomials have nonnegative integral coefficients. -/
theorem coeff_laurentQuantumBinomial_nonneg (n k : ℕ) (d : ℤ) :
    0 ≤ (laurentQuantumBinomial n k).coeff d := by
  rw [coeff_laurentQuantumBinomial_eq_card]
  positivity

/-- A shift occurs in a quantum binomial precisely when a subset realizes its exponent. -/
theorem coeff_laurentQuantumBinomial_ne_zero_iff (n k : ℕ) (d : ℤ) :
    (laurentQuantumBinomial n k).coeff d ≠ 0 ↔
      ∃ s ⊆ range n, s.card = k ∧
        2 * (∑ i ∈ s, (i : ℤ)) - (k : ℤ) * ((n : ℤ) - 1) = d := by
  rw [coeff_laurentQuantumBinomial_eq_card]
  simp only [Nat.cast_ne_zero, ne_eq, card_eq_zero, filter_eq_empty_iff]
  simp only [not_forall, not_not, exists_prop, mem_powersetCard, and_assoc]

/-- There is an explicit finite family of shifts, with `n.choose k` members, whose monomials
sum to the symmetric quantum binomial. Repeated exponents retain their multiplicity. -/
theorem exists_shifts_laurentQuantumBinomial (n k : ℕ) :
    ∃ d : Fin (n.choose k) → ℤ,
      laurentQuantumBinomial n k = ∑ i, T (d i) := by
  let S := (range n).powersetCard k
  have hcard : S.card = n.choose k := by simp [S]
  let e : Fin (n.choose k) ≃ S :=
    (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
  refine ⟨fun i ↦ 2 * (∑ j ∈ (e i).val, (j : ℤ)) - (k : ℤ) * ((n : ℤ) - 1), ?_⟩
  rw [laurentQuantumBinomial_eq_sum_powersetCard]
  rw [← sum_coe_sort S]
  exact (e.sum_comp _).symm

end TauCeti
