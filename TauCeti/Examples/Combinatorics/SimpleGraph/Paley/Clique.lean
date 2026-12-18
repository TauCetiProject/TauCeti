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
  arc-transitivity `TauCeti.exists_iso_apply_eq_apply_eq`, to cliques containing `0` and `1`,
  which are checked exhaustively.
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

/-- A set of vertices is a clique of the Paley graph when, for any two distinct elements, one of
their differences is a square. -/
theorem isClique_paleyGraph {F : Type*} [Field F] {s : Finset F}
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → IsSquare (x - y) ∨ IsSquare (y - x)) :
    (paleyGraph F).IsClique (s : Set F) :=
  fun x hx y hy hxy ↦ paleyGraph_adj.2 ⟨hxy, h x hx y hy hxy⟩

/-- If `ω ≤ m` follows from the square-root bound, and `s` is a clique with `m` vertices, then
`α = ω = m`. -/
theorem indepNum_eq_and_cliqueNum_eq_of_isClique {F : Type*} [Field F] [Finite F]
    {m : ℕ} (hF : Nat.card F % 4 = 1) (hq : √(Nat.card F) < m + 1) {s : Finset F}
    (hs : (paleyGraph F).IsClique (s : Set F)) (hsm : #s = m) :
    (paleyGraph F).indepNum = m ∧ (paleyGraph F).cliqueNum = m := by
  rw [← cliqueNum_paleyGraph_eq_indepNum hF, and_self]
  refine le_antisymm ?_ (hsm ▸ hs.card_le_cliqueNum)
  have h := (indepNum_le_sqrt_and_cliqueNum_le_sqrt hF).2
  exact Nat.lt_succ_iff.mp (by exact_mod_cast h.trans_lt hq)

example : (paleyGraph (ZMod 5)).indepNum = 2 ∧ (paleyGraph (ZMod 5)).cliqueNum = 2 := by
  refine indepNum_eq_and_cliqueNum_eq_of_isClique (s := {0, 1}) (by simp) ?_ ?_ (by decide)
  · rw [Nat.card_zmod, Real.sqrt_lt' (by norm_num)]
    norm_num
  · exact isClique_paleyGraph (by decide)

example : (paleyGraph (ZMod 13)).indepNum = 3 ∧ (paleyGraph (ZMod 13)).cliqueNum = 3 := by
  refine indepNum_eq_and_cliqueNum_eq_of_isClique (s := {0, 1, 4}) (by simp) ?_ ?_ (by decide)
  · rw [Nat.card_zmod, Real.sqrt_lt' (by norm_num)]
    norm_num
  · exact isClique_paleyGraph (by decide)

/-- In a field in which `-1` is a square, if there are no distinct `c`, `d` outside `{0, 1}` with
`c`, `d`, `c - 1`, `d - 1` and `c - d` all squares, that is, no clique `{0, 1, c, d}` of the Paley
graph, then the Paley graph has no clique with `4` vertices: by arc-transitivity, an edge of such a
clique can be moved to `{0, 1}`. -/
theorem cliqueNum_le_three {F : Type*} [Field F] [Finite F] (hsq : IsSquare (-1 : F))
    (h : ∀ c d : F, c ≠ 0 → d ≠ 0 → c ≠ 1 → d ≠ 1 → c ≠ d → IsSquare c → IsSquare d →
      IsSquare (c - 1) → IsSquare (d - 1) → ¬IsSquare (c - d)) :
    (paleyGraph F).cliqueNum ≤ 3 := by
  classical
  by_contra! h4
  obtain ⟨s, hs⟩ := (paleyGraph F).exists_isNClique_cliqueNum
  obtain ⟨t, hts, ht⟩ := exists_subset_card_eq (hs.card_eq ▸ h4 : 4 ≤ #s)
  obtain ⟨u, v, w, x, huv, huw, hux, hvw, hvx, hwx, rfl⟩ := card_eq_four.1 ht
  have hc := hs.isClique.subset (by exact_mod_cast hts)
  have h01 : (paleyGraph F).Adj 0 1 := by
    rw [paleyGraph_adj]
    exact ⟨zero_ne_one, .inr (by simp)⟩
  obtain ⟨e, heu, hev⟩ := exists_iso_apply_eq_apply_eq (hc (by simp) (by simp) huv) h01
  -- The images of `w` and `x` are adjacent to each other and to `e u = 0` and `e v = 1`.
  have he {a b : F} (ha : a ∈ ({u, v, w, x} : Finset F)) (hb : b ∈ ({u, v, w, x} : Finset F))
      (hab : a ≠ b) : e a ≠ e b ∧ IsSquare (e a - e b) :=
    (paleyGraph_adj_iff_of_isSquare_neg_one hsq).1
      (e.map_adj_iff.2 (hc (by exact_mod_cast ha) (by exact_mod_cast hb) hab))
  obtain ⟨hw0, hw0'⟩ := heu ▸ he (b := u) (by simp) (by simp) huw.symm
  obtain ⟨hx0, hx0'⟩ := heu ▸ he (b := u) (by simp) (by simp) hux.symm
  obtain ⟨hw1, hw1'⟩ := hev ▸ he (b := v) (by simp) (by simp) hvw.symm
  obtain ⟨hx1, hx1'⟩ := hev ▸ he (b := v) (by simp) (by simp) hvx.symm
  obtain ⟨hwx', hwx''⟩ := he (by simp) (by simp) hwx
  rw [sub_zero] at hw0' hx0'
  exact h (e w) (e x) hw0 hx0 hw1 hx1 hwx' hw0' hx0' hw1' hx1' hwx''

-- Over `𝔽₁₇` the square-root bound gives only `ω ≤ 4`, and in fact `α = ω = 3`.
example : (paleyGraph (ZMod 17)).indepNum = 3 ∧ (paleyGraph (ZMod 17)).cliqueNum = 3 := by
  rw [← cliqueNum_paleyGraph_eq_indepNum (by simp), and_self]
  refine le_antisymm (cliqueNum_le_three (by decide) (by decide)) ?_
  exact (isClique_paleyGraph (s := ({0, 1, 2} : Finset (ZMod 17))) (by decide)).card_le_cliqueNum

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
