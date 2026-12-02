/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Ramsey.UpperBound
import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.Data.ZMod.Defs
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Small two-colour Ramsey numbers

This file computes the two-colour Ramsey numbers `R(3, 3) = 6`, `R(3, 4) = 9` and `R(3, 5) = 14`.
The upper bounds come from the recurrence `R(s + 2, t + 2) ≤ R(s + 1, t + 2) + R(s + 2, t + 1)` and
its strict form for even terms, in `TauCeti.Combinatorics.Ramsey.UpperBound`. The lower bounds
come from explicit graphs, through `TauCeti.lt_ramseyNumber_of_indepSetFree_of_cliqueFree`.

* The pentagon `SimpleGraph.cycleGraph 5` has neither a triangle nor an independent set of three
  vertices, so `R(3, 3) > 5`.
* On `ZMod 13`, join two vertices when their difference is a nonzero cube, that is one of
  `1, 5, 8, 12` (the circulant graph with these jumps; the set is closed under negation). This
  graph has no triangle and no independent set of five vertices, so `R(3, 5) > 13`.

The value `R(3, 4) = 9` then follows by combining `R(3, 4) < R(2, 4) + R(3, 3) = 10`, valid since
both terms are even, with `14 ≤ R(3, 5) ≤ R(2, 5) + R(3, 4) = 5 + R(3, 4)`; the same inequality
gives `R(3, 5) ≤ 14`. The finite checks on the explicit graphs are decided by the kernel.

## Main results

* `TauCeti.ramseyNumber_three_three`: `R(3, 3) = 6`.
* `TauCeti.ramseyNumber_three_four`: `R(3, 4) = 9`.
* `TauCeti.ramseyNumber_three_five`: `R(3, 5) = 14`.

## References

* R. E. Greenwood and A. M. Gleason, *Combinatorial relations and chromatic graphs*, Canadian
  Journal of Mathematics 7 (1955), 1–7: Theorem 1 and §3, including the cubic-residue colouring of
  the complete graph on `13` vertices.
* S. P. Radziszowski, *Small Ramsey numbers*, Electronic Journal of Combinatorics, Dynamic Survey
  DS1, Table Ia (§2.1).
-/

public section

open SimpleGraph

namespace TauCeti

/-- The pentagon has no independent set of three vertices. -/
private theorem indepSetFree_three_cycleGraph_five : (cycleGraph 5).IndepSetFree 3 := by
  rw [← cliqueFree_compl]
  by_contra h
  let φ := topEmbeddingOfNotCliqueFree h
  have hφ (i j : Fin 3) (hij : i ≠ j) : (cycleGraph 5)ᶜ.Adj (φ i) (φ j) :=
    φ.map_adj_iff.2 hij
  have key : ∀ a b : Fin 5, (cycleGraph 5)ᶜ.Adj a b → ∀ c, (cycleGraph 5)ᶜ.Adj a c →
      ¬(cycleGraph 5)ᶜ.Adj b c := by
    decide
  exact key _ _ (hφ 0 1 (by decide)) _ (hφ 0 2 (by decide)) (hφ 1 2 (by decide))

/-- The graph on `ZMod 13` joining two vertices whose difference is a nonzero cube, one of
`1, 5, 8, 12`, has no triangle. -/
private theorem cliqueFree_three_circulantGraph_cubes :
    (circulantGraph ({1, 5, 8, 12} : Set (ZMod 13))).CliqueFree 3 := by
  by_contra h
  let φ := topEmbeddingOfNotCliqueFree h
  have hφ (i j : Fin 3) (hij : i ≠ j) :
      (circulantGraph ({1, 5, 8, 12} : Set (ZMod 13))).Adj (φ i) (φ j) :=
    φ.map_adj_iff.2 hij
  have key : ∀ a b : ZMod 13, (circulantGraph ({1, 5, 8, 12} : Set (ZMod 13))).Adj a b →
      ∀ c, (circulantGraph ({1, 5, 8, 12} : Set (ZMod 13))).Adj a c →
        ¬(circulantGraph ({1, 5, 8, 12} : Set (ZMod 13))).Adj b c := by
    decide +kernel
  exact key _ _ (hφ 0 1 (by decide)) _ (hφ 0 2 (by decide)) (hφ 1 2 (by decide))

/-- The graph on `ZMod 13` joining two vertices whose difference is a nonzero cube, one of
`1, 5, 8, 12`, has no independent set of five vertices. -/
private theorem indepSetFree_five_circulantGraph_cubes :
    (circulantGraph ({1, 5, 8, 12} : Set (ZMod 13))).IndepSetFree 5 := by
  rw [← cliqueFree_compl]
  by_contra h
  let φ := topEmbeddingOfNotCliqueFree h
  let G := (circulantGraph ({1, 5, 8, 12} : Set (ZMod 13)))ᶜ
  have hφ (i j : Fin 5) (hij : i ≠ j) : decide (G.Adj (φ i) (φ j)) :=
    decide_eq_true (φ.map_adj_iff.2 hij)
  -- The quantifiers are interleaved with the adjacency hypotheses, so that the kernel only
  -- extends tuples of vertices that are already pairwise adjacent. Each hypothesis is stated
  -- through `decide`, because instance search does not find a decision procedure for the nested
  -- statement with the adjacency propositions themselves.
  have key : ∀ a b : ZMod 13, decide (G.Adj a b) →
      ∀ c, decide (G.Adj a c) → decide (G.Adj b c) →
      ∀ d, decide (G.Adj a d) → decide (G.Adj b d) → decide (G.Adj c d) →
      ∀ e, decide (G.Adj a e) → decide (G.Adj b e) → decide (G.Adj c e) →
        ¬decide (G.Adj d e) := by
    decide +kernel
  exact key _ _ (hφ 0 1 (by decide)) _ (hφ 0 2 (by decide)) (hφ 1 2 (by decide))
    _ (hφ 0 3 (by decide)) (hφ 1 3 (by decide)) (hφ 2 3 (by decide))
    _ (hφ 0 4 (by decide)) (hφ 1 4 (by decide)) (hφ 2 4 (by decide)) (hφ 3 4 (by decide))

/-- `R(3, 3) = 6`. -/
@[simp]
theorem ramseyNumber_three_three : ramseyNumber ![3, 3] = 6 := by
  have hle := ramseyNumber_fin_two_le_add 1 1
  have hlt := lt_ramseyNumber_of_indepSetFree_of_cliqueFree indepSetFree_three_cycleGraph_five
    (cliqueFree_three_cycleGraph (by decide))
  simp only [Nat.reduceAdd, ramseyNumber_two_left, ramseyNumber_two_right, Fintype.card_fin]
    at hle hlt
  omega

/-- `R(3, 5) > 13`, witnessed by the cubic-residue graph on `ZMod 13`. -/
private theorem thirteen_lt_ramseyNumber_three_five : 13 < ramseyNumber ![3, 5] := by
  have h := lt_ramseyNumber_of_indepSetFree_of_cliqueFree indepSetFree_five_circulantGraph_cubes
    cliqueFree_three_circulantGraph_cubes
  rwa [ZMod.card, ramseyNumber_comm] at h

/-- `R(3, 4) = 9`. -/
@[simp]
theorem ramseyNumber_three_four : ramseyNumber ![3, 4] = 9 := by
  have hlt := ramseyNumber_fin_two_lt_add_of_even_of_even 1 2
    (by simp only [Nat.reduceAdd, ramseyNumber_two_left]; decide)
    (by simp only [Nat.reduceAdd, ramseyNumber_three_three]; decide)
  have hle := ramseyNumber_fin_two_le_add 1 3
  have h13 := thirteen_lt_ramseyNumber_three_five
  simp only [Nat.reduceAdd, ramseyNumber_two_left, ramseyNumber_three_three] at hlt hle
  omega

/-- `R(3, 5) = 14`. -/
@[simp]
theorem ramseyNumber_three_five : ramseyNumber ![3, 5] = 14 := by
  have hle := ramseyNumber_fin_two_le_add 1 3
  have h13 := thirteen_lt_ramseyNumber_three_five
  simp only [Nat.reduceAdd, ramseyNumber_two_left, ramseyNumber_three_four] at hle
  omega

end TauCeti
