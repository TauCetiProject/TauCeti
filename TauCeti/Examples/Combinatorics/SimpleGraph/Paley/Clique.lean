/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Paley.Clique
public import TauCeti.Examples.Combinatorics.SimpleGraph.Paley.Basic
import Mathlib.Data.Fintype.Parity

/-!
# Examples of cliques in Paley graphs

The clique number `ω` and the independence number `α` of small Paley graphs, from the square-root
bound `TauCeti.indepNum_le_sqrt_and_cliqueNum_le_sqrt` and its sharpness for square orders,
`TauCeti.indepNum_eq_and_cliqueNum_eq_of_sq`.

* For the square orders `9, 25, 49` the bound is attained: `α = ω = 3, 5, 7`. Over `𝔽₉` the
  subfield `𝔽₃` is a clique, since `-1` is a square in `𝔽₉`.
* For `q = 5, 13, 17` the bound `√q` is not attained: `α = ω = 2, 3, 3`. For `q = 5` and `q = 13`
  an edge, respectively a triangle, together with the square-root bound decides `ω`. For `q = 17`
  the bound only gives `ω ≤ 4`; that there is no clique of size `4` reduces, by the
  arc-transitivity in `TauCeti.cliqueNum_paleyGraph_le_three`, to cliques containing `0` and `1`,
  which are checked exhaustively. The cliques themselves are checked through
  `TauCeti.isClique_paleyGraph_iff`, and `α = ω` follows from
  `TauCeti.indepNum_eq_and_cliqueNum_eq_of_isClique`.
* The hypothesis `q ≡ 1 (mod 4)` is needed: the complete Paley graphs of `𝔽₇` and `𝔽₄` have
  `ω = 7 > √7` and `ω = 4 ≠ √4`.
-/

public section

open Finset SimpleGraph TauCeti

namespace TauCeti.PaleyExample

/-! ### Square orders -/

-- Over `𝔽₉` the subfield `𝔽₃` is a clique: its nonzero elements `±1` are squares in `𝔽₉`.
example : (paleyGraph F9).IsClique (Set.range (algebraMap (ZMod 3) F9)) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
  rw [paleyGraph_adj]
  refine ⟨hab, ?_⟩
  revert a b
  decide

example : (paleyGraph F9).indepNum = 3 ∧ (paleyGraph F9).cliqueNum = 3 :=
  indepNum_eq_and_cliqueNum_eq_of_sq (by simp [card_F9]) (by simp [card_F9])

example : (paleyGraph (GaloisField 5 2)).indepNum = 5 ∧
    (paleyGraph (GaloisField 5 2)).cliqueNum = 5 :=
  indepNum_eq_and_cliqueNum_eq_of_sq (by simp [GaloisField.card]) (by simp [GaloisField.card])

example : (paleyGraph (GaloisField 7 2)).indepNum = 7 ∧
    (paleyGraph (GaloisField 7 2)).cliqueNum = 7 :=
  indepNum_eq_and_cliqueNum_eq_of_sq (by simp [GaloisField.card]) (by simp [GaloisField.card])

/-! ### Non-square orders -/

example : (paleyGraph (ZMod 5)).indepNum = 2 ∧ (paleyGraph (ZMod 5)).cliqueNum = 2 := by
  refine indepNum_eq_and_cliqueNum_eq_of_isClique (s := {0, 1}) (by simp) ?_ ?_ (by decide)
  · rw [Nat.card_zmod, Real.sqrt_lt' (by norm_num)]
    norm_num
  · exact isClique_paleyGraph_iff.2 (by decide)

example : (paleyGraph (ZMod 13)).indepNum = 3 ∧ (paleyGraph (ZMod 13)).cliqueNum = 3 := by
  refine indepNum_eq_and_cliqueNum_eq_of_isClique (s := {0, 1, 4}) (by simp) ?_ ?_ (by decide)
  · rw [Nat.card_zmod, Real.sqrt_lt' (by norm_num)]
    norm_num
  · exact isClique_paleyGraph_iff.2 (by decide)

-- Over `𝔽₁₇` the square-root bound gives only `ω ≤ 4`, and in fact `α = ω = 3`.
example : (paleyGraph (ZMod 17)).indepNum = 3 ∧ (paleyGraph (ZMod 17)).cliqueNum = 3 := by
  rw [← cliqueNum_paleyGraph_eq_indepNum (by simp), and_self]
  refine le_antisymm (cliqueNum_paleyGraph_le_three (by decide) (by decide)) ?_
  exact ((isClique_paleyGraph_iff (s := (({0, 1, 2} : Finset (ZMod 17)) : Set (ZMod 17)))).2
    (by decide)).card_le_cliqueNum

/-! ### The hypothesis `q ≡ 1 (mod 4)` -/

-- Over `𝔽₇` the Paley graph is complete, with `ω = 7 > √7`.
example : (paleyGraph (ZMod 7)).cliqueNum = 7 ∧ √7 < 7 := by
  rw [paleyGraph_eq_top (by decide), cliqueNum_top, Nat.card_zmod, Real.sqrt_lt' (by norm_num)]
  norm_num

-- Over `𝔽₄ = 𝔽₂²` the Paley graph is complete, with `ω = 4`, not `2`.
example : (paleyGraph (GaloisField 2 2)).cliqueNum = 4 := by
  rw [paleyGraph_galoisField_two_two_eq_top, cliqueNum_top, GaloisField.card 2 2 two_ne_zero]
  rfl

end TauCeti.PaleyExample
