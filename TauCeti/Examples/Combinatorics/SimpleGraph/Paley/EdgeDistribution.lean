/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Combinatorics.SimpleGraph.Clique.Density
import TauCeti.Combinatorics.SimpleGraph.Paley.EdgeDistribution
import TauCeti.Examples.Combinatorics.SimpleGraph.Paley.Basic

/-!
# Examples of edge counts in Paley graphs

Write `e(S, T)` for the number of ordered adjacent pairs in `S × T`. For a finite field with
`q ≡ 1 (mod 4)` elements, `TauCeti.abs_card_interedges_paleyGraph_sub_le` bounds the discrepancy
`|e(S, T) - |S| |T| / 2|` by `(√q + 2) √(|S| |T|) / 2`. This file evaluates both sides.

* For `S = T = F` the count is `q (q - 1) / 2` (`TauCeti.card_interedges_paleyGraph_univ_univ`), so
  the discrepancy is `q / 2`. Over `𝔽₉` these are `36` and `9/2`.
* If `q = m²`, the subfield with `m` elements is a clique, so its count is `m (m - 1)`
  (`TauCeti.card_interedges_paleyGraph_image_algebraMap`): it is `6` for `𝔽₃ ⊆ 𝔽₉`, `20` for
  `𝔽₅ ⊆ 𝔽₂₅` and `42` for `𝔽₇ ⊆ 𝔽₄₉`.
* If `q = m²`, the sharper bound `TauCeti.abs_card_interedges_paleyGraph_sub_le'`, centred at
  `(q - 1) |S| |T| / (2 q)`, is an equality when `S = T` is an independent set with `m` elements
  (`TauCeti.abs_card_interedges_paleyGraph_sub_eq_of_isIndepSet`). Over `𝔽₉` such a set is
  `{0, 1 + i, 2 + 2i}`, the multiple of `𝔽₃` by the non-square `1 + i`.
* The hypothesis `q ≡ 1 (mod 4)` is needed: the Paley graph of `𝔽₇` is complete, and `S = T = 𝔽₇`
  has discrepancy `35/2`, above the bound `(√7 + 2) · 7/2`.
-/

open Finset SimpleGraph TauCeti

namespace TauCeti.PaleyExample

/-! ### All vertices -/

-- Over `𝔽₉` there are `36` ordered adjacent pairs, and the discrepancy is `9/2`.
example : #((paleyGraph F9).interedges univ univ) = 36 ∧
    |(#((paleyGraph F9).interedges univ univ) : ℝ) - 9 * 9 / 2| = 9 / 2 := by
  have h9 : Nat.card F9 = 9 := Nat.card_eq_fintype_card.trans card_F9
  have hF : Nat.card F9 % 4 = 1 := by rw [h9]
  have h := abs_card_interedges_paleyGraph_univ_univ_sub hF
  rw [h9, Nat.cast_ofNat] at h
  exact ⟨by rw [card_interedges_paleyGraph_univ_univ hF, h9], h⟩

/-! ### Subfields of fields of square order -/

-- The subfield `𝔽₃` of `𝔽₉` spans `6` ordered adjacent pairs.
example : #((paleyGraph F9).interedges (univ.image (algebraMap (ZMod 3) F9))
    (univ.image (algebraMap (ZMod 3) F9))) = 6 := by
  rw [card_interedges_paleyGraph_image_algebraMap
    (QuadraticAlgebra.finrank_eq_two (-1 : ZMod 3) 0 ▸ even_two), ZMod.card]

-- The subfield `𝔽₅` of `𝔽₂₅` spans `20` ordered adjacent pairs.
example [DecidableEq (GaloisField 5 2)] :
    #((paleyGraph (GaloisField 5 2)).interedges (univ.image (algebraMap (ZMod 5) _))
      (univ.image (algebraMap (ZMod 5) _))) = 20 := by
  rw [card_interedges_paleyGraph_image_algebraMap
    (by rw [GaloisField.finrank 5 two_ne_zero]; exact even_two), ZMod.card]

-- The subfield `𝔽₇` of `𝔽₄₉` spans `42` ordered adjacent pairs.
example [DecidableEq (GaloisField 7 2)] :
    #((paleyGraph (GaloisField 7 2)).interedges (univ.image (algebraMap (ZMod 7) _))
      (univ.image (algebraMap (ZMod 7) _))) = 42 := by
  rw [card_interedges_paleyGraph_image_algebraMap
    (by rw [GaloisField.finrank 7 two_ne_zero]; exact even_two), ZMod.card]

-- For `𝔽₃` in `𝔽₉` the discrepancy is `3/2`, and the bound is `15/2`.
example : |(6 : ℝ) - 3 * 3 / 2| = 3 / 2 ∧ (√9 + 2) * √(3 * 3) / 2 = 15 / 2 := by
  have h9 : √(9 : ℝ) = 3 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  norm_num [h9, abs_of_pos]

/-! ### Independent sets attain the expander mixing bound -/

-- Over `𝔽₉` the multiple `{0, 1 + i, 2 + 2i}` of `𝔽₃` by the non-square `1 + i` is independent, so
-- it attains the bound.
example : ¬IsSquare (1 + .omega : F9) ∧
    let S : Finset F9 := {0, 1 + .omega, 2 + 2 * .omega}
    (paleyGraph F9).IsIndepSet S ∧
      |(#((paleyGraph F9).interedges S S) : ℝ) -
          ((Nat.card F9 : ℝ) - 1) / 2 * #S * #S / Nat.card F9| =
        (√(Nat.card F9) + 1) / 2 *
          √(#S * #S * (1 - #S / Nat.card F9) * (1 - #S / Nat.card F9)) := by
  refine ⟨by decide, ?_⟩
  intro S
  have hS : (paleyGraph F9).IsIndepSet S := by
    intro x hx y hy _ h
    rw [mem_coe] at hx hy
    rw [paleyGraph_adj] at h
    revert x y
    decide
  exact ⟨hS, abs_card_interedges_paleyGraph_sub_eq_of_isIndepSet hS
    (by rw [Nat.card_eq_fintype_card, card_F9]; decide)⟩

/-! ### The hypothesis `q ≡ 1 (mod 4)` -/

-- Over `𝔽₇` the count is `42`, and the discrepancy `35/2` exceeds `(√7 + 2) · 7/2`.
example : #((paleyGraph (ZMod 7)).interedges univ univ) = 42 ∧
    (√7 + 2) * √(7 * 7) / 2 < |(42 : ℝ) - 7 * 7 / 2| := by
  have h : (paleyGraph (ZMod 7)).IsClique (univ : Finset (ZMod 7)) := by
    rw [paleyGraph_eq_top (by decide)]
    exact IsClique.top _
  refine ⟨by rw [h.card_interedges_self, card_univ, ZMod.card], ?_⟩
  have h7 : √(7 : ℝ) < 3 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  rw [Real.sqrt_mul_self (by norm_num), abs_of_pos (by norm_num)]
  linarith

end TauCeti.PaleyExample
