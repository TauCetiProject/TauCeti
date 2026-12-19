/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import TauCeti.Combinatorics.Ramsey.Basic
import TauCeti.Combinatorics.Hypergraph.TwoColoring
import TauCeti.Combinatorics.Ramsey.Uniformity.Two
import TauCeti.Combinatorics.SetFamily.ConstantWeight

/-!
# Spencer's lower bound for diagonal Ramsey numbers

If `e · (binom(k, 2) · binom(n, k - 2) + 1) · 2 ≤ 2 ^ binom(k, 2)`, then some colouring of the
edges of the complete graph on `n` vertices with two colours has no set of `k` vertices all of
whose edges have one colour, so `n < R(k, k)` (Spencer, 1977, as Zhao's notes attribute it).

The proof applies the two-colouring criterion `TauCeti.exists_two_coloring_of_card_nbhd_le`,
a consequence of the symmetric Lovász local lemma, to the hypergraph whose vertices are the
2-element subsets of `Fin n`, that is, the edges of the complete graph, and whose hyperedges are
the families `s.powersetCard 2` for the sets `s` of `k` vertices. Each hyperedge has `binom(k, 2)`
elements. Two such families meet exactly when the two sets have at least two common vertices, so
each hyperedge meets at most `binom(k, 2) · binom(n, k - 2)` other hyperedges. A colouring of the
2-element subsets with no monochromatic set of `k` vertices gives `n < R(k, k)` through the
hypergraph Ramsey number of uniformity two.

## Main statements

* `TauCeti.lt_ramseyNumber_of_exp_mul_le`: Spencer's criterion
  `e · (binom(k, 2) · binom(n, k - 2) + 1) · 2 ≤ 2 ^ binom(k, 2) → n < R(k, k)`.

## References

* Y. Zhao, *Probabilistic Methods in Combinatorics*, lecture notes for MIT 18.226 (Fall 2022),
  version of 18 June 2024, Theorem 1.1.9 and its proof, p. 6.
-/

public section

open Finset

namespace TauCeti

/-- **Spencer's lower bound** for diagonal Ramsey numbers: if
`e · (binom(k, 2) · binom(n, k - 2) + 1) · 2 ≤ 2 ^ binom(k, 2)`, then `n < R(k, k)`. -/
theorem lt_ramseyNumber_of_exp_mul_le {n k : ℕ}
    (h : Real.exp 1 * ((k.choose 2 * n.choose (k - 2) + 1 : ℕ) : ℝ) * 2 ≤ 2 ^ k.choose 2) :
    n < ramseyNumber ![k, k] := by
  classical
  -- The hypergraph on the 2-element subsets of `Fin n` whose hyperedges are the families of
  -- 2-element subsets of the sets of `k` vertices.
  set H := (powersetCard k (univ : Finset (Fin n))).image (powersetCard 2)
  have hcard : ∀ e ∈ H, k.choose 2 ≤ #e := forall_mem_image.2 fun s hs ↦ by
    rw [card_powersetCard, (mem_powersetCard.1 hs).2]
  have hdeg : ∀ e ∈ H, #{f ∈ H | f ≠ e ∧ ¬Disjoint e f} ≤ k.choose 2 * n.choose (k - 2) :=
    forall_mem_image.2 fun s hs ↦ by
      -- Drop the condition `f ≠ e`, then pull the filter back through `powersetCard 2`.
      refine (card_le_card (monotone_filter_right _ fun _ _ h ↦ h.2)).trans ?_
      rw [filter_image]
      refine card_image_le.trans ((card_le_card (monotone_filter_right _ fun a _ h ↦ ?_)).trans
        ((card_filter_powersetCard_le_card_inter_le_mul_choose univ s k 2).trans ?_))
      · rwa [disjoint_powersetCard_powersetCard, not_lt, inter_comm] at h
      · rw [inter_univ, (mem_powersetCard.1 hs).2, card_univ, Fintype.card_fin]
        exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (Nat.sub_le n 2))
  obtain ⟨c, hc⟩ := exists_two_coloring_of_card_nbhd_le hcard hdeg (by exact_mod_cast h)
  -- The colouring of the 2-element subsets by `c` has no monochromatic set of `k` vertices.
  rw [Matrix.vec_single_eq_const, Matrix.vecCons_const, ← hypergraphRamseyNumber_two_uniformity,
    ← not_le, ← hypergraphRamseyProp_iff, hypergraphRamseyProp_iff_forall, not_forall]
  refine ⟨fun t ↦ finTwoEquiv.symm (c t), fun ⟨b, S, hS, hb⟩ ↦ ?_⟩
  obtain ⟨u, hu, v, hv, huv⟩ := hc _ (mem_image_of_mem _ (mem_powersetCard.2 ⟨subset_univ S, hS⟩))
  rw [mem_powersetCard] at hu hv
  exact huv (finTwoEquiv.symm.injective ((hb u hu.2 hu.1).trans (hb v hv.2 hv.1).symm))

end TauCeti
