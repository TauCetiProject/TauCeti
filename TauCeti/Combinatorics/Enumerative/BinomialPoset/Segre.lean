/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.BinomialPoset
public import TauCeti.Order.Grade.Segre

/-!
# Segre products of binomial posets

The Segre product `P ∗ Q` of two binomial posets, which consists of the pairs in `P × Q` whose
components have the same grade, is a binomial poset, and its factorial function is the product of
those of `P` and `Q`. For example, the pairs `(S, T)` of finite subsets of two infinite sets with
`#S = #T` form a binomial poset with factorial function `n ↦ (n!)²`, so that its generating
functions are the series `∑ aₙ xⁿ / (n!)²`.

## Main results

* `TauCeti.IsBinomialPoset.segreProduct`: the Segre product of binomial posets with factorial
  functions `B` and `C` is a binomial poset with factorial function `n ↦ B n * C n`.
* `TauCeti.isBinomialPoset_segreProduct_finset`: the pairs of finite subsets of the same size of two
  infinite types form a binomial poset with factorial function `n ↦ n! ^ 2`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.18, Example 3.18.3(d).
-/

public section

open Finset

namespace TauCeti

/-- The Segre product of binomial posets with factorial functions `B` and `C` is a binomial poset
with factorial function `n ↦ B n * C n`. -/
theorem IsBinomialPoset.segreProduct {P Q : Type*} [PartialOrder P] [PartialOrder Q] [OrderBot P]
    [OrderBot Q] [LocallyFiniteOrder P] [LocallyFiniteOrder Q] [GradeMinOrder ℕ P]
    [GradeMinOrder ℕ Q] [LocallyFiniteOrder (SegreProduct P Q)] {B C : ℕ → ℕ}
    (hP : IsBinomialPoset P B) (hQ : IsBinomialPoset Q C) :
    IsBinomialPoset (SegreProduct P Q) fun n ↦ B n * C n := by
  classical
  refine isBinomialPoset_iff_card_atoms_mul.2
    ⟨SegreProduct.nonempty_nat_orderEmbedding hP.infinite_chain hQ.infinite_chain,
      by simp [hP.factorial_zero, hQ.factorial_zero], fun s t hst ↦ ?_⟩
  -- The atoms of `[s, t]` are the pairs of an atom of `[s.1, t.1]` and an atom of `[s.2, t.2]`.
  have hatoms : {u ∈ Icc s t | s ⋖ u} =
      ({u ∈ Icc (s : P × Q).1 (t : P × Q).1 | (s : P × Q).1 ⋖ u} ×ˢ
        {v ∈ Icc (s : P × Q).2 (t : P × Q).2 | (s : P × Q).2 ⋖ v}).subtype _ := by
    ext u
    simp only [mem_subtype, mem_filter, mem_Icc, mem_product, SegreProduct.le_iff,
      SegreProduct.covBy_iff]
    tauto
  obtain ⟨h₁, h₂⟩ := SegreProduct.lt_iff.1 hst
  have hB := hP.card_atoms_mul h₁
  have hC := hQ.card_atoms_mul h₂
  simp only [← SegreProduct.grade_eq_fst, ← SegreProduct.grade_eq_snd] at hB hC
  rw [hatoms, card_subtype, filter_true_of_mem, card_product, mul_mul_mul_comm, hB, hC]
  -- The components of such a pair have equal grades, one more than the common grade of `s`.
  intro u hu
  simp only [mem_product, mem_filter] at hu
  rw [hu.1.2.grade_eq_add_one, hu.2.2.grade_eq_add_one, s.property]

/-- The pairs `(S, T)` of finite subsets of two infinite types with `#S = #T` form a binomial poset,
in which an interval of length `n` has `(n!)²` maximal chains. -/
theorem isBinomialPoset_segreProduct_finset (α β : Type*) [DecidableEq α] [DecidableEq β]
    [Infinite α] [Infinite β] :
    IsBinomialPoset (SegreProduct (Finset α) (Finset β)) fun n ↦ n.factorial ^ 2 := by
  simpa only [sq] using (isBinomialPoset_finset α).segreProduct (isBinomialPoset_finset β)

end TauCeti
