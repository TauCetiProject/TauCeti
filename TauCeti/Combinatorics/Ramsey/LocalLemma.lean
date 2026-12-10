/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import TauCeti.Combinatorics.Ramsey.Basic
import TauCeti.Combinatorics.Hypergraph.TwoColoring
import TauCeti.Combinatorics.SetFamily.ConstantWeight

/-!
# Spencer's lower bound for diagonal Ramsey numbers

If `e · (binom(k, 2) · binom(n, k - 2) + 1) · 2 ≤ 2 ^ binom(k, 2)`, then some colouring of the
edges of the complete graph on `n` vertices with two colours has no set of `k` vertices all of
whose edges have one colour, so `n < R(k, k)` (Spencer, 1977, as Zhao's notes attribute it).

The proof applies the two-colouring criterion `TauCeti.exists_two_coloring_of_card_nbhd_le`,
a consequence of the symmetric Lovász local lemma, to the hypergraph whose vertices are the edges
of the complete graph on `Fin n` and whose hyperedges are the edge sets of the sets of `k`
vertices. Each hyperedge has `binom(k, 2)` elements. Two sets of `k` vertices whose edge sets meet
have at least two common vertices, so each hyperedge meets at most
`binom(k, 2) · binom(n, k - 2)` other hyperedges.

## Main statements

* `TauCeti.lt_ramseyNumber_of_exp_mul_le`: Spencer's criterion
  `e · (binom(k, 2) · binom(n, k - 2) + 1) · 2 ≤ 2 ^ binom(k, 2) → n < R(k, k)`.

## References

* Y. Zhao, *Probabilistic Methods in Combinatorics*, lecture notes for MIT 18.226 (Fall 2022),
  version of 18 June 2024, Theorem 1.1.9 and its proof, p. 6.
-/

public section

open Finset SimpleGraph

namespace TauCeti

/-- **Spencer's lower bound** for diagonal Ramsey numbers: if
`e · (binom(k, 2) · binom(n, k - 2) + 1) · 2 ≤ 2 ^ binom(k, 2)`, then `n < R(k, k)`. -/
theorem lt_ramseyNumber_of_exp_mul_le {n k : ℕ}
    (h : Real.exp 1 * ((k.choose 2 * n.choose (k - 2) + 1 : ℕ) : ℝ) * 2 ≤ 2 ^ k.choose 2) :
    n < ramseyNumber ![k, k] := by
  classical
  -- The hypergraph on the edges of the complete graph on `Fin n` whose hyperedges are the edge
  -- sets `E s` of the sets `s` of `k` vertices.
  set E : Finset (Fin n) → Finset (Sym2 (Fin n)) := fun s ↦ s.offDiag.image Sym2.mk.uncurry
    with hE
  have hcard : ∀ e ∈ (powersetCard k univ).image E, k.choose 2 ≤ #e := by
    intro e he
    obtain ⟨s, hs, rfl⟩ := mem_image.1 he
    rw [hE, Sym2.card_image_offDiag, (mem_powersetCard.1 hs).2]
  have hdeg : ∀ e ∈ (powersetCard k univ).image E,
      #{f ∈ (powersetCard k univ).image E | f ≠ e ∧ ¬Disjoint e f} ≤
        k.choose 2 * n.choose (k - 2) := by
    intro e he
    obtain ⟨s, hs, rfl⟩ := mem_image.1 he
    have hsub : {f ∈ (powersetCard k univ).image E | f ≠ E s ∧ ¬Disjoint (E s) f} ⊆
        {t ∈ powersetCard k (univ : Finset (Fin n)) | ¬Disjoint (E s) (E t)}.image E := by
      intro f hf
      obtain ⟨hf, -, hdisj⟩ := mem_filter.1 hf
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hf
      exact mem_image_of_mem E (mem_filter.2 ⟨ht, hdisj⟩)
    refine (card_le_card hsub).trans (card_image_le.trans
      ((card_filter_powersetCard_not_disjoint_image_offDiag_le (mem_powersetCard.1 hs).2).trans ?_))
    rw [card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (Nat.sub_le n 2))
  obtain ⟨c, hc⟩ := exists_two_coloring_of_card_nbhd_le hcard hdeg (by exact_mod_cast h)
  -- The colouring of the edges by `c` has no monochromatic set of `k` vertices.
  rw [Matrix.vec_single_eq_const, Matrix.vecCons_const]
  let C : TopEdgeLabeling (Fin n) (Fin 2) :=
    EdgeLabeling.mk (fun x y _ ↦ finTwoEquiv.symm (c s(x, y))) fun x y _ ↦ by rw [Sym2.eq_swap]
  have hC : ∀ b, (C.labelGraph b).CliqueFree k := by
    intro b s hs
    have key (z) (hz : z ∈ E s) : finTwoEquiv.symm (c z) = b := by
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.1 hz
      rw [mem_offDiag] at hxy
      obtain ⟨hadj, hb⟩ := (EdgeLabeling.labelGraph_adj x y).1
        (hs.isClique (mem_coe.2 hxy.1) (mem_coe.2 hxy.2.1) hxy.2.2)
      rw [← EdgeLabeling.get_eq C x y hadj, EdgeLabeling.get_mk] at hb
      rwa [Function.uncurry_apply_pair]
    obtain ⟨u, hu, v, hv, huv⟩ :=
      hc _ (mem_image_of_mem E (mem_powersetCard.2 ⟨subset_univ s, hs.card_eq⟩))
    exact huv (finTwoEquiv.symm.injective ((key u hu).trans (key v hv).symm))
  simpa using lt_ramseyNumber_of_forall_cliqueFree C hC

end TauCeti
