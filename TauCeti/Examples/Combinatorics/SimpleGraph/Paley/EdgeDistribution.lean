/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Combinatorics.SimpleGraph.Clique.Density
import TauCeti.Combinatorics.SimpleGraph.Degree
import TauCeti.Combinatorics.SimpleGraph.Density
import TauCeti.Combinatorics.SimpleGraph.Paley.Clique
import TauCeti.Combinatorics.SimpleGraph.Paley.EdgeDistribution
import TauCeti.Data.Nat.Cast.Field
import TauCeti.Examples.Combinatorics.SimpleGraph.Paley.Basic

/-!
# Examples of edge counts in Paley graphs

Write `e(S, T)` for the number of ordered adjacent pairs in `S × T`. For a finite field with
`q ≡ 1 (mod 4)` elements, `TauCeti.abs_card_interedges_paleyGraph_sub_le` bounds the discrepancy
`|e(S, T) - |S| |T| / 2|` by `(√q + 2) √(|S| |T|) / 2`. This file evaluates both sides.

* For `S = T = F` the count is `q (q - 1) / 2`, so the discrepancy is `q / 2`.
* If `q = m²`, the subfield with `m` elements is a clique, so its count is `m (m - 1)`: it is `6`
  for `𝔽₃ ⊆ 𝔽₉`, `20` for `𝔽₅ ⊆ 𝔽₂₅` and `42` for `𝔽₇ ⊆ 𝔽₄₉`.
* If `q = m²`, the sharper bound `TauCeti.abs_card_interedges_paleyGraph_sub_le'`, centred at
  `(q - 1) |S| |T| / (2 q)`, is an equality when `S = T` is an independent set with `m` elements;
  both sides are `(q - 1) / 2`. Over `𝔽₉` such a set is `{0, 1 + i, 2 + 2i}`, the multiple of `𝔽₃`
  by the non-square `1 + i`.
* The hypothesis `q ≡ 1 (mod 4)` is needed: the Paley graph of `𝔽₇` is complete, and `S = T = 𝔽₇`
  has discrepancy `35/2`, above the bound `(√7 + 2) · 7/2`.
-/

open Finset SimpleGraph TauCeti

namespace TauCeti.PaleyExample

/-! ### All vertices -/

section Univ

attribute [local instance] Fintype.ofFinite

-- There are `q (q - 1) / 2` ordered adjacent pairs, so the discrepancy is `q / 2`.
example {F : Type*} [Field F] [Finite F] [DecidableEq F] (hF : Nat.card F % 4 = 1) :
    #((paleyGraph F).interedges univ univ) = Nat.card F * ((Nat.card F - 1) / 2) ∧
      |(#((paleyGraph F).interedges univ univ) : ℝ) - #(univ : Finset F) * #(univ : Finset F) / 2| =
        Nat.card F / 2 := by
  have h : #((paleyGraph F).interedges univ univ) = Nat.card F * ((Nat.card F - 1) / 2) := by
    rw [card_interedges_univ_univ, (paleyGraph_isSRGWith hF).regular.two_mul_card_edgeFinset,
      Nat.card_eq_fintype_card]
  refine ⟨h, ?_⟩
  rw [h, card_univ, ← Nat.card_eq_fintype_card, Nat.cast_mul, Nat.cast_sub_one_div_two (by omega),
    ← abs_neg, ← abs_of_nonneg (show (0 : ℝ) ≤ Nat.card F / 2 by positivity)]
  congr 1
  ring

end Univ

/-! ### Subfields of fields of square order -/

-- The subfield `𝔽₃` of `𝔽₉` spans `6` ordered adjacent pairs.
example : #((paleyGraph F9).interedges (univ.image (algebraMap (ZMod 3) F9))
    (univ.image (algebraMap (ZMod 3) F9))) = 6 := by
  rw [IsClique.card_interedges_self,
    card_image_of_injective _ (algebraMap (ZMod 3) F9).injective, card_univ, ZMod.card]
  simpa using isClique_paleyGraph_range_algebraMap (F := F9)
    (QuadraticAlgebra.finrank_eq_two (-1 : ZMod 3) 0 ▸ even_two)

-- The subfield `𝔽₅` of `𝔽₂₅` spans `20` ordered adjacent pairs.
example [DecidableEq (GaloisField 5 2)] :
    #((paleyGraph (GaloisField 5 2)).interedges (univ.image (algebraMap (ZMod 5) _))
      (univ.image (algebraMap (ZMod 5) _))) = 20 := by
  rw [IsClique.card_interedges_self,
    card_image_of_injective _ (algebraMap (ZMod 5) _).injective, card_univ, ZMod.card]
  simpa using isClique_paleyGraph_range_algebraMap (F := GaloisField 5 2) (K := ZMod 5)
    (by rw [GaloisField.finrank 5 two_ne_zero]; exact even_two)

-- The subfield `𝔽₇` of `𝔽₄₉` spans `42` ordered adjacent pairs.
example [DecidableEq (GaloisField 7 2)] :
    #((paleyGraph (GaloisField 7 2)).interedges (univ.image (algebraMap (ZMod 7) _))
      (univ.image (algebraMap (ZMod 7) _))) = 42 := by
  rw [IsClique.card_interedges_self,
    card_image_of_injective _ (algebraMap (ZMod 7) _).injective, card_univ, ZMod.card]
  simpa using isClique_paleyGraph_range_algebraMap (F := GaloisField 7 2) (K := ZMod 7)
    (by rw [GaloisField.finrank 7 two_ne_zero]; exact even_two)

-- For `𝔽₃` in `𝔽₉` the discrepancy is `3/2`, and the bound is `15/2`.
example : |(6 : ℝ) - 3 * 3 / 2| = 3 / 2 ∧ (√9 + 2) * √(3 * 3) / 2 = 15 / 2 := by
  have h9 : √(9 : ℝ) = 3 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  norm_num [h9, abs_of_pos]

/-! ### Independent sets attain the expander mixing bound -/

-- If `q = m²`, an independent set with `m` elements attains the expander mixing bound.
example {F : Type*} [Field F] [Finite F] [DecidableEq F] {S : Finset F}
    (hS : (paleyGraph F).IsIndepSet S) (hq : Nat.card F = #S ^ 2) :
    |(#((paleyGraph F).interedges S S) : ℝ) - ((Nat.card F : ℝ) - 1) / 2 * #S * #S / Nat.card F| =
      (√(Nat.card F) + 1) / 2 * √(#S * #S * (1 - #S / Nat.card F) * (1 - #S / Nat.card F)) := by
  have hm : (1 : ℝ) ≤ #S := by
    have : 0 < #S ^ 2 := hq ▸ Nat.card_pos
    exact_mod_cast Nat.pos_of_ne_zero (by rintro h; simp [h] at this)
  rw [interedges_self_eq_empty_iff.2 hS, hq]
  push_cast
  rw [Real.sqrt_sq (by positivity), show (#S * #S * (1 - #S / #S ^ 2) * (1 - #S / #S ^ 2) : ℝ) =
    (#S - 1) ^ 2 by field_simp, Real.sqrt_sq (by linarith), card_empty, Nat.cast_zero, zero_sub,
    abs_neg, show (((#S : ℝ) ^ 2 - 1) / 2 * #S * #S / #S ^ 2 : ℝ) = (#S ^ 2 - 1) / 2 by field_simp,
    abs_of_nonneg (by nlinarith)]
  ring

-- Over `𝔽₉` the multiple `{0, 1 + i, 2 + 2i}` of `𝔽₃` by the non-square `1 + i` is such a set.
example : ¬IsSquare (1 + .omega : F9) ∧
    (paleyGraph F9).IsIndepSet ({0, 1 + .omega, 2 + 2 * .omega} : Finset F9) := by
  refine ⟨by decide, fun x hx y hy _ h ↦ ?_⟩
  rw [mem_coe] at hx hy
  rw [paleyGraph_adj] at h
  revert x y
  decide

/-! ### The hypothesis `q ≡ 1 (mod 4)` -/

-- Over `𝔽₇` the count is `42`, and the discrepancy `35/2` exceeds `(√7 + 2) · 7/2`.
example : #((paleyGraph (ZMod 7)).interedges univ univ) = 42 ∧
    (√7 + 2) * √(7 * 7) / 2 < |(42 : ℝ) - 7 * 7 / 2| := by
  have h : (paleyGraph (ZMod 7)).IsClique (univ : Finset (ZMod 7)) := by
    rw [paleyGraph_eq_top (by decide)]
    exact fun _ _ _ _ h ↦ h
  refine ⟨by rw [h.card_interedges_self, card_univ, ZMod.card], ?_⟩
  have h7 : √(7 : ℝ) < 3 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  rw [Real.sqrt_mul_self (by norm_num), abs_of_pos (by norm_num)]
  linarith

end TauCeti.PaleyExample
