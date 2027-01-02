/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Paley.Clique
public import TauCeti.Examples.Combinatorics.SimpleGraph.Paley.Basic
import Mathlib.Data.Fintype.Parity
import Mathlib.Tactic.NormNum.Prime
import TauCeti.FieldTheory.Finite.EulerCriterion

/-!
# Examples of cliques in Paley graphs

The clique number `ω` and the independence number `α` of small Paley graphs, from the square-root
bound `TauCeti.indepNum_le_sqrt_and_cliqueNum_le_sqrt` and its sharpness for square orders,
`TauCeti.indepNum_eq_and_cliqueNum_eq_of_sq`.

* For the square orders `9, 25, 49` the bound is attained: `α = ω = 3, 5, 7`. The
  subfields `𝔽₃`, `𝔽₅` and `𝔽₇`, over which these fields have degree `2`, are cliques. Over
  `𝔽₁₂₅`, of odd degree `3` over `𝔽₅`, the subfield `𝔽₅` is not.
* For orders `5` and `13` we get `α = ω = 2` and `α = ω = 3`, respectively. In these cases
  an edge, respectively a triangle, together with the square-root bound decides `ω`.
* For orders `17, 29, 37, 41, 53, 61` the square-root bound alone leaves room for a larger
  clique. We obtain `α = ω = 3, 4, 4, 5, 5, 5`, respectively, by testing the common neighbours
  of `0` and `1` for smaller cliques using `TauCeti.cliqueFree_paleyGraph_iff`.
* The hypothesis `q ≡ 1 (mod 4)` is needed: the complete Paley graphs of `𝔽₇` and `𝔽₄` have
  `ω = 7 > √7` and `ω = 4 ≠ √4`.
-/

public section

open Finset SimpleGraph TauCeti

namespace TauCeti.PaleyExample

/-! ### Square orders -/

-- The subfields `𝔽₃ ⊆ 𝔽₉`, `𝔽₅ ⊆ 𝔽₂₅` and `𝔽₇ ⊆ 𝔽₄₉` are cliques.
example : (paleyGraph F9).IsClique (Set.range (algebraMap (ZMod 3) F9)) :=
  isClique_paleyGraph_range_algebraMap
    (QuadraticAlgebra.finrank_eq_two (-1 : ZMod 3) 0 ▸ even_two)

example : (paleyGraph (GaloisField 5 2)).IsClique (Set.range (algebraMap (ZMod 5) _)) :=
  isClique_paleyGraph_range_algebraMap (by rw [GaloisField.finrank 5 two_ne_zero]; exact even_two)

example : (paleyGraph (GaloisField 7 2)).IsClique (Set.range (algebraMap (ZMod 7) _)) :=
  isClique_paleyGraph_range_algebraMap (by rw [GaloisField.finrank 7 two_ne_zero]; exact even_two)

-- Even degree is needed: `2` is not a square in `𝔽₁₂₅`, so `𝔽₅` is not a clique there.
example : ¬(paleyGraph (GaloisField 5 3)).IsClique (Set.range (algebraMap (ZMod 5) _)) := by
  have hodd : Odd (Module.finrank (ZMod 5) (GaloisField 5 3)) := by
    rw [GaloisField.finrank 5 three_ne_zero]
    decide
  have hsq {a : ZMod 5} (ha : ¬IsSquare a) : ¬IsSquare (algebraMap _ (GaloisField 5 3) a) :=
    FiniteField.not_isSquare_algebraMap_iff.2 ⟨ha, hodd⟩
  intro h
  have := (paleyGraph_adj.1 (h ⟨2, rfl⟩ ⟨0, rfl⟩
    ((algebraMap (ZMod 5) (GaloisField 5 3)).injective.ne (by decide)))).2
  rw [← map_sub, ← map_sub] at this
  exact this.elim (hsq (by decide)) (hsq (by decide))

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

example : (paleyGraph (ZMod 17)).indepNum = 3 ∧ (paleyGraph (ZMod 17)).cliqueNum = 3 :=
  indepNum_eq_and_cliqueNum_eq_of_noSquareClique (n := 2) (by simp)
    {0, 1, 2}
    {2, 9, 16}
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

example : (paleyGraph (ZMod 29)).indepNum = 4 ∧ (paleyGraph (ZMod 29)).cliqueNum = 4 :=
  indepNum_eq_and_cliqueNum_eq_of_noSquareClique (n := 3) (by simp)
    {0, 1, 5, 6}
    {5, 6, 7, 23, 24, 25}
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

local instance : Fact (Nat.Prime 37) := ⟨by norm_num⟩

example : (paleyGraph (ZMod 37)).indepNum = 4 ∧ (paleyGraph (ZMod 37)).cliqueNum = 4 :=
  indepNum_eq_and_cliqueNum_eq_of_noSquareClique (n := 3) (by simp)
    {0, 1, 4, 11}
    {4, 10, 11, 12, 26, 27, 28, 34}
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

local instance : Fact (Nat.Prime 41) := ⟨by norm_num⟩

example : (paleyGraph (ZMod 41)).indepNum = 5 ∧ (paleyGraph (ZMod 41)).cliqueNum = 5 :=
  indepNum_eq_and_cliqueNum_eq_of_noSquareClique (n := 4) (by simp)
    {0, 1, 2, 10, 33}
    {2, 5, 9, 10, 21, 32, 33, 37, 40}
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

local instance : Fact (Nat.Prime 53) := ⟨by norm_num⟩

example : (paleyGraph (ZMod 53)).indepNum = 5 ∧ (paleyGraph (ZMod 53)).cliqueNum = 5 :=
  indepNum_eq_and_cliqueNum_eq_of_noSquareClique (n := 4) (by simp)
    {0, 1, 7, 11, 17}
    {7, 10, 11, 16, 17, 25, 29, 37, 38, 43, 44, 47}
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

local instance : Fact (Nat.Prime 61) := ⟨by norm_num⟩

example : (paleyGraph (ZMod 61)).indepNum = 5 ∧ (paleyGraph (ZMod 61)).cliqueNum = 5 :=
  indepNum_eq_and_cliqueNum_eq_of_noSquareClique (n := 4) (by simp)
    {0, 1, 4, 5, 20}
    {4, 5, 13, 14, 15, 16, 20, 42, 46, 47, 48, 49, 57, 58}
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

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
