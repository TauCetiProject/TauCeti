/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.Ramsey.SmallValues
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.Combinatorics.SimpleGraph.Clique.Translation
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Regression examples: small Ramsey numbers of complete graphs

These examples exercise the graph Ramsey numbers `R(f) = ramseyNumber f` from a downstream module,
through public statements only.

* *Values from the definition.* The two-colour numbers `R(s, t)` for `s, t ≤ 4` other than
  `R(4, 4)`; the number `2` with no colours, the demand itself with one colour, and three-colour
  numbers with a demand `0`, `1` or `2`. The pentagon, with its sides in one colour and its
  diagonals in the other, shows that six vertices are needed for a monochromatic triangle. With
  infinitely many colours the finite Ramsey theorem fails: colouring distinct edges distinctly
  leaves no monochromatic triangle on any number of vertices, so the infimum is `0`.
* *Upper bounds.* The bounds on `R(3, 3)`, `R(3, 4)`, `R(3, 5)`, `R(4, 4)` and `R(3, 3, 3)`
  given by the recurrence of Greenwood and Gleason, the binomial bound
  `R(s + 1, t + 1) ≤ binom(s + t, s)` and the parity refinement, derived from those theorems and
  the values `R(2, t) = t` and `R(3, 3) = 6`, together with instances showing that the hypotheses
  of the recurrence and of the parity refinement cannot be dropped.
* *Circulant colourings.* The circulant graphs on `ZMod 5` (jumps `±1`, the pentagon) and on
  `ZMod 8` (jumps `±1` and `4`) witness `R(3, 3) > 5` and `R(3, 4) > 8`. The circulant colourings
  on `ZMod 8`, `ZMod 13` (jumps the nonzero cubes `1, 5, 8, 12`) and `ZMod 17` (jumps the nonzero
  squares, the Paley graph) have monochromatic sets one vertex short of the demands of
  `R(3, 4) = 9`, `R(3, 5) = 14` and `R(4, 4) = 18`. That they avoid those demands is checked here
  for `ZMod 8` and proved for `ZMod 13` and `ZMod 17` in `TauCeti.Combinatorics.Ramsey.SmallValues`.
  Multiplication by the non-square `3` is an isomorphism from the Paley graph on `ZMod 17` to its
  complement.

## References

* R. E. Greenwood and A. M. Gleason, *Combinatorial relations and chromatic graphs*, Canadian
  Journal of Mathematics 7 (1955), 1–7.
* S. P. Radziszowski, *Small Ramsey numbers*, Electronic Journal of Combinatorics, Dynamic Survey
  DS1, §1, §2.1 and §6.
-/

open Finset SimpleGraph TauCeti

/-! ### Values from the definition -/

-- A demand `0` is met by the empty set.
example (t : ℕ) : ramseyNumber ![0, t] = 0 :=
  ramseyNumber_eq_zero_iff.2 ⟨0, rfl⟩

example (s : ℕ) : ramseyNumber ![s, 0] = 0 :=
  ramseyNumber_eq_zero_iff.2 ⟨1, rfl⟩

-- A demand `1` is met by every vertex, once every demand is positive.
example (t : ℕ) : ramseyNumber ![1, t + 1] = 1 :=
  ramseyNumber_eq_one_iff.2 ⟨Fin.forall_fin_two.2 ⟨one_ne_zero, t.succ_ne_zero⟩, 0, rfl⟩

example (s : ℕ) : ramseyNumber ![s + 1, 1] = 1 :=
  ramseyNumber_eq_one_iff.2 ⟨Fin.forall_fin_two.2 ⟨s.succ_ne_zero, one_ne_zero⟩, 1, rfl⟩

-- A demand `2` is met by any edge of its colour.
example : ramseyNumber ![2, 4] = 4 := by
  simp

example : ramseyNumber ![4, 2] = 4 := by
  simp

-- The remaining values with entries at most `4`.
example : ramseyNumber ![3, 3] = 6 := by
  simp

example : ramseyNumber ![3, 4] = 9 := by
  simp

example : ramseyNumber ![4, 3] = 9 := by
  rw [ramseyNumber_comm, ramseyNumber_three_four]

-- With no colours the number is `2`: there is no colouring of an edge.
example (f : Fin 0 → ℕ) : ramseyNumber f = 2 := by
  simp

-- With one colour the number is the demand.
example (s : ℕ) : ramseyNumber ![s] = s := by
  simp

-- Three colours: a demand `0` or `1` fixes the number.
example : ramseyNumber ![0, 3, 3] = 0 :=
  ramseyNumber_eq_zero_iff.2 ⟨0, rfl⟩

example : ramseyNumber ![1, 3, 3] = 1 :=
  ramseyNumber_eq_one_iff.2 ⟨by decide, 0, rfl⟩

-- Three colours: a colour with demand `2` can be dropped, so `R(3, 3, 2) = R(3, 3) = 6`.
example : ramseyNumber ![3, 3, 2] = 6 := by
  rw [← ramseyNumber_subtype_ne_of_eq_two (k := 2) rfl,
    ← ramseyNumber_comp_equiv _ (finSuccAboveEquiv 2), ← ramseyNumber_three_three]
  congr 1
  decide

-- The pentagon with its sides in colour `0` and its diagonals in colour `1` has no monochromatic
-- triangle, so five vertices are not enough for `R(3, 3)`.
example : ¬RamseyProp ![3, 3] 5 := by
  rw [ramseyProp_iff_forall_isNIndepSet_or_isNClique]
  push Not
  refine ⟨(cycleGraph 5)ᶜ, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · exact cliqueFree_three_cycleGraph (by decide) u (by simpa using hu)
  · exact indepSetFree_three_cycleGraph_five u (by simpa using hu)

-- `R(3, 3) = 6` is the least number of vertices with the property; the property then holds on
-- every larger number of vertices.
example (n : ℕ) : RamseyProp ![3, 3] n ↔ 6 ≤ n := by
  rw [ramseyProp_iff_ramseyNumber_le, ramseyNumber_three_three]

-- With infinitely many colours no number of vertices has the property: colouring distinct edges
-- with distinct colours leaves no monochromatic triangle. So the infimum is `0`, and `0 ≤ 2`
-- although the property fails on two vertices.
example : ramseyNumber (fun _ : ℕ ↦ 3) = 0 ∧ ¬RamseyProp (fun _ : ℕ ↦ 3) 2 := by
  have h (n : ℕ) : ¬RamseyProp (fun _ : ℕ ↦ 3) n := by
    intro hn
    let e := Fintype.equivFin (Sym2 (Fin n))
    let C : TopEdgeLabeling (Fin n) ℕ :=
      EdgeLabeling.mk (fun x y _ ↦ e s(x, y)) fun x y _ ↦ by rw [Sym2.eq_swap]
    obtain ⟨k, s, hs⟩ := ramseyProp_iff.1 hn C
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.1 hs
    obtain ⟨hab', hk⟩ := (TopEdgeLabeling.labelGraph_adj a b).1 hab
    obtain ⟨hac', hk'⟩ := (TopEdgeLabeling.labelGraph_adj a c).1 hac
    rw [EdgeLabeling.get_mk] at hk hk'
    have he : (e s(a, b) : ℕ) = e s(a, c) := hk.trans hk'.symm
    exact hbc.ne (Sym2.congr_right.1 (e.injective (Fin.val_injective he)))
  refine ⟨?_, h 2⟩
  rw [ramseyNumber_def, Set.eq_empty_of_forall_notMem (s := {n | RamseyProp _ n}) h,
    Nat.sInf_empty]

/-! ### Upper bounds -/

-- The recurrence with `R(2, 3) = R(3, 2) = 3` gives `R(3, 3) ≤ 6`, and so does the binomial
-- bound.
example : ramseyNumber ![3, 3] ≤ 6 := by
  have h := ramseyNumber_fin_two_le_add 1 1
  rwa [ramseyNumber_two_left, ramseyNumber_two_right] at h

example : ramseyNumber ![3, 3] ≤ 6 :=
  ramseyNumber_fin_two_le_choose 2 2

-- The binomial bounds `R(3, 4) ≤ 10`, `R(3, 5) ≤ 15` and `R(4, 4) ≤ 20` are not sharp.
example : ramseyNumber ![3, 4] ≤ 10 :=
  ramseyNumber_fin_two_le_choose 2 3

example : ramseyNumber ![3, 5] ≤ 15 :=
  ramseyNumber_fin_two_le_choose 2 4

example : ramseyNumber ![4, 4] ≤ 20 :=
  ramseyNumber_fin_two_le_choose 3 3

-- For `s = 0` and for `t = 1` the binomial bound is an equality.
example (t : ℕ) : ramseyNumber ![1, t + 1] = (0 + t).choose 0 :=
  le_antisymm (ramseyNumber_fin_two_le_choose 0 t)
    (by
      rw [Nat.choose_zero_right]
      exact ramseyNumber_pos_iff.2 (Fin.forall_fin_two.2 ⟨one_pos, t.succ_pos⟩))

example (s : ℕ) : ramseyNumber ![s + 1, 2] = (s + 1).choose s := by
  simp

-- `R(2, 4) = 4` and `R(3, 3) = 6` are even, so the parity refinement gives `R(3, 4) ≤ 9`.
example : ramseyNumber ![3, 4] ≤ 9 := by
  have h := ramseyNumber_fin_two_lt_add_of_even_of_even 1 2
    (by simp only [Nat.reduceAdd, ramseyNumber_two_left]; decide)
    (by simp only [Nat.reduceAdd, ramseyNumber_three_three]; decide)
  simp only [Nat.reduceAdd, ramseyNumber_two_left, ramseyNumber_three_three] at h
  omega

-- The recurrence with `R(2, 5) = 5` and `R(3, 4) ≤ 9` gives `R(3, 5) ≤ 14`.
example (h : ramseyNumber ![3, 4] ≤ 9) : ramseyNumber ![3, 5] ≤ 14 := by
  have hle := ramseyNumber_fin_two_le_add 1 3
  simp only [Nat.reduceAdd, ramseyNumber_two_left] at hle
  omega

-- The recurrence with `R(3, 4) = R(4, 3) ≤ 9` gives `R(4, 4) ≤ 18`.
example (h : ramseyNumber ![3, 4] ≤ 9) : ramseyNumber ![4, 4] ≤ 18 := by
  have hle := ramseyNumber_fin_two_le_add 2 2
  rw [ramseyNumber_comm 4 3] at hle
  simp only [Nat.reduceAdd] at hle
  omega

-- The multicolour recurrence with `R(2, 3, 3) = R(3, 2, 3) = R(3, 3, 2) = 6` gives
-- `R(3, 3, 3) ≤ 17`.
example : ramseyNumber ![3, 3, 3] ≤ 17 := by
  have hlow (k : Fin 3) :
      ramseyNumber (Function.update ![3, 3, 3] k (![3, 3, 3] k - 1)) = 6 := by
    have hk : Function.update ![3, 3, 3] k (![3, 3, 3] k - 1) k = 2 := by
      rw [Function.update_self]
      revert k
      decide
    rw [← ramseyNumber_subtype_ne_of_eq_two hk,
      ← ramseyNumber_comp_equiv _ (finSuccAboveEquiv k), ← ramseyNumber_three_three]
    congr 1
    revert k
    decide
  have hle := ramseyNumber_add_card_le ![3, 3, 3] (by decide)
  simp only [Fintype.card_fin, Fin.sum_univ_three] at hle
  rw [hlow, hlow, hlow] at hle
  omega

-- With one colour the recurrence is an equality: `R(s + 2) + 1 = 2 + R(s + 1)`.
example (s : ℕ) :
    ramseyNumber ![s + 2] + Fintype.card (Fin 1) =
      2 + ∑ k, ramseyNumber (Function.update ![s + 2] k (![s + 2] k - 1)) := by
  simp only [ramseyNumber_of_unique, Fin.default_eq_zero, Matrix.cons_val_fin_one,
    Fintype.card_unique, univ_unique, Function.update_eq_const_of_subsingleton,
    Function.const_apply, sum_singleton]
  omega

-- The hypothesis `2 ≤ f k` of the recurrence is needed: `R(1, 1) + 2 = 3`, while
-- `2 + R(0, 1) + R(1, 0) = 2`.
example :
    ¬ramseyNumber ![1, 1] + Fintype.card (Fin 2) ≤
      2 + ∑ k, ramseyNumber (Function.update ![1, 1] k (![1, 1] k - 1)) := by
  have h1 : ramseyNumber ![1, 1] = 1 := ramseyNumber_eq_one_iff.2 ⟨by decide, 0, rfl⟩
  have h0 (k : Fin 2) : ramseyNumber (Function.update ![1, 1] k (![1, 1] k - 1)) = 0 :=
    ramseyNumber_eq_zero_iff.2 ⟨k, by fin_cases k <;> simp⟩
  simp [h1, h0]

-- The evenness hypotheses of the parity refinement are needed: `R(3, 3) = R(2, 3) + R(3, 2)`, with
-- both terms odd.
example : ramseyNumber ![3, 3] = ramseyNumber ![2, 3] + ramseyNumber ![3, 2] := by
  simp

/-! ### Circulant colourings -/

-- The pentagon as the circulant graph on `ZMod 5` with jumps `±1` witnesses `R(3, 3) > 5`.
example : 5 < ramseyNumber ![3, 3] := by
  let G := circulantGraph ({1, 4} : Set (ZMod 5))
  have hs : G.IndepSetFree 3 := by
    rw [← cliqueFree_compl]
    exact cliqueFree_three_iff.2 (by decide)
  have ht : G.CliqueFree 3 := cliqueFree_three_iff.2 (by decide)
  have h := lt_ramseyNumber_of_indepSetFree_of_cliqueFree hs ht
  rwa [ZMod.card] at h

-- The circulant graph on `ZMod 8` with jumps `±1` and `4` has no triangle and no independent set
-- of four vertices, a direct witness of `R(3, 4) > 8`.
example : 8 < ramseyNumber ![3, 4] := by
  let G := circulantGraph ({1, 4, 7} : Set (ZMod 8))
  have hGc : ∀ x y, Gᶜ.Adj x y ↔ x - y ∈ ({2, 3, 5, 6} : Finset (ZMod 8)) := by
    decide
  have hs : G.IndepSetFree 4 := (cliqueFree_compl _).1 (cliqueFree_four_of_adj_iff hGc (by decide))
  have ht : G.CliqueFree 3 := cliqueFree_three_iff.2 (by decide)
  have h := lt_ramseyNumber_of_indepSetFree_of_cliqueFree hs ht
  rwa [ZMod.card, ramseyNumber_comm] at h

-- Its largest monochromatic sets have `2` and `3` vertices.
example : (circulantGraph ({1, 4, 7} : Set (ZMod 8))).IsNClique 2 {0, 1} ∧
    (circulantGraph ({1, 4, 7} : Set (ZMod 8))).IsNIndepSet 3 {0, 2, 5} := by
  decide

-- The cubic-residue graph on `ZMod 13` has an edge and an independent set of `4` vertices, one
-- vertex fewer than the demands `3` and `5` of `R(3, 5)`. That it has no triangle and no
-- independent set of `5` vertices is proved in `TauCeti.Combinatorics.Ramsey.SmallValues`.
example : (circulantGraph ({1, 5, 8, 12} : Set (ZMod 13))).IsNClique 2 {0, 1} ∧
    (circulantGraph ({1, 5, 8, 12} : Set (ZMod 13))).IsNIndepSet 4 {0, 2, 4, 6} := by
  decide

-- The Paley graph on `ZMod 17`, whose jumps are the nonzero squares `±1, ±2, ±4, ±8`, has
-- monochromatic triangles in both colours, one vertex fewer than the demand `4` of `R(4, 4)`. That
-- it has no monochromatic set of `4` vertices is proved in
-- `TauCeti.Combinatorics.Ramsey.SmallValues`.
example : (circulantGraph ({1, 2, 4, 8, 9, 13, 15, 16} : Set (ZMod 17))).IsNClique 3 {0, 1, 2} ∧
    (circulantGraph ({1, 2, 4, 8, 9, 13, 15, 16} : Set (ZMod 17))).IsNIndepSet 3 {0, 3, 6} := by
  decide

-- Multiplication by the non-square `3` maps the nonzero squares onto the non-squares, so it is an
-- isomorphism from the Paley graph on `ZMod 17` to its complement, exchanging the two colours.
example : circulantGraph ({1, 2, 4, 8, 9, 13, 15, 16} : Set (ZMod 17)) ≃g
    (circulantGraph ({1, 2, 4, 8, 9, 13, 15, 16} : Set (ZMod 17)))ᶜ where
  toFun x := 3 * x
  invFun x := 6 * x
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' {a b} := by revert a b; decide
