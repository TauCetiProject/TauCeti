/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Ramsey.UpperBound
import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.Combinatorics.SimpleGraph.Clique.Translation
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Small Ramsey numbers

This file computes the two-colour Ramsey numbers `R(3, 3) = 6`, `R(3, 4) = 9`, `R(3, 5) = 14` and
`R(4, 4) = 18`, and the three-colour number `R(3, 3, 3) = 17`, following Greenwood and Gleason.
The upper bounds come from the recurrence `R(s + 2, t + 2) ≤ R(s + 1, t + 2) + R(s + 2, t + 1)` and
its strict form for even terms, in `TauCeti.Combinatorics.Ramsey.UpperBound`; for three colours,
from the multicolour recurrence and `R(2, 3, 3) = R(3, 3) = 6`
(`TauCeti.ramseyNumber_subtype_ne_of_eq_two`). The lower bounds come from explicit colourings,
through `TauCeti.lt_ramseyNumber_of_indepSetFree_of_cliqueFree` and
`TauCeti.lt_ramseyNumber_of_forall_cliqueFree`.

* The pentagon `SimpleGraph.cycleGraph 5` has neither a triangle nor an independent set of three
  vertices, so `R(3, 3) > 5`.
* On `ZMod 13`, join two vertices when their difference is a nonzero cube, that is one of
  `1, 5, 8, 12` (the circulant graph with these jumps; the set is closed under negation). This
  graph has no triangle and no independent set of five vertices, so `R(3, 5) > 13`.
* The Paley graph on `ZMod 17`, the circulant graph whose jumps are the nonzero squares
  `±1, ±2, ±4, ±8`, has neither a clique nor an independent set of four vertices, so
  `R(4, 4) > 17`.
* On the field with `16` elements, written as `𝔽₂[x]/(x⁴ + x + 1)` in coordinates of `(ZMod 2)⁴`,
  colour the edge between `a ≠ b` by the coset of `a − b` modulo the subgroup of nonzero cubes,
  which has index `3`. Each coset is sum-free, so no triangle is monochromatic and
  `R(3, 3, 3) > 16`.

The value `R(3, 4) = 9` then follows by combining `R(3, 4) < R(2, 4) + R(3, 3) = 10`, valid since
both terms are even, with `14 ≤ R(3, 5) ≤ R(2, 5) + R(3, 4) = 5 + R(3, 4)`; the same inequality
gives `R(3, 5) ≤ 14`. The finite checks on the cubic-residue graph are decided by the kernel. For
the Paley graph and the field with `16` elements, the colour of an edge depends only on the
difference of its ends, and the absence of monochromatic cliques is checked by translating a
clique so that it contains `0` (`TauCeti.cliqueFree_three_of_adj_iff` and
`TauCeti.cliqueFree_four_of_adj_iff`); this finite condition is decided by `decide`.

## Main results

* `TauCeti.ramseyNumber_three_three`: `R(3, 3) = 6`.
* `TauCeti.ramseyNumber_three_four`: `R(3, 4) = 9`.
* `TauCeti.ramseyNumber_three_five`: `R(3, 5) = 14`.
* `TauCeti.ramseyNumber_four_four`: `R(4, 4) = 18`.
* `TauCeti.ramseyNumber_three_three_three`: `R(3, 3, 3) = 17`.

## References

* R. E. Greenwood and A. M. Gleason, *Combinatorial relations and chromatic graphs*, Canadian
  Journal of Mathematics 7 (1955), 1–7: Theorem 1 (`R(3, 3) = 6`), §3 (`R(3, 4) = 9`,
  `R(3, 5) = 14`, `R(4, 4) = 18`, with the cubic and quadratic residue colourings) and Theorem 4
  (`R(3, 3, 3) = 17`, with the colouring by cubic cosets in the field with `16` elements).
* S. P. Radziszowski, *Small Ramsey numbers*, Electronic Journal of Combinatorics, Dynamic Survey
  DS1, Table Ia, §2.1, and §6.
-/

public section

open SimpleGraph

namespace TauCeti

/-- The graph on `ZMod 13` joining two vertices whose difference is a nonzero cube, one of
`1, 5, 8, 12`, has no triangle. -/
private theorem cliqueFree_three_circulantGraph_cubes :
    (circulantGraph ({1, 5, 8, 12} : Set (ZMod 13))).CliqueFree 3 :=
  cliqueFree_three_iff.2 (by decide +kernel)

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

/-- `R(4, 4) > 17`: the Paley graph on `ZMod 17`, the circulant graph whose jumps are the nonzero
squares `±1, ±2, ±4, ±8`, has neither a clique nor an independent set of four vertices. -/
private theorem seventeen_lt_ramseyNumber_four_four : 17 < ramseyNumber ![4, 4] := by
  let G := circulantGraph ({1, 2, 4, 8} : Set (ZMod 17))
  have hG : ∀ x y, G.Adj x y ↔ x - y ∈ ({1, 2, 4, 8, 9, 13, 15, 16} : Finset (ZMod 17)) := by
    decide
  have hGc : ∀ x y, Gᶜ.Adj x y ↔ x - y ∈ ({3, 5, 6, 7, 10, 11, 12, 14} : Finset (ZMod 17)) := by
    decide
  simpa using lt_ramseyNumber_of_indepSetFree_of_cliqueFree
    ((cliqueFree_compl _).1 (cliqueFree_four_of_adj_iff hGc (by decide)))
    (cliqueFree_four_of_adj_iff hG (by decide))

/-- `R(4, 4) = 18`. -/
@[simp]
theorem ramseyNumber_four_four : ramseyNumber ![4, 4] = 18 := by
  have hle := ramseyNumber_fin_two_le_add 2 2
  rw [ramseyNumber_comm 4 3] at hle
  simp only [Nat.reduceAdd, ramseyNumber_three_four] at hle
  have := seventeen_lt_ramseyNumber_four_four
  omega

/-- The field with `16` elements written in the basis `1, x, x², x³` of `𝔽₂[x]/(x⁴ + x + 1)`: the
additive group `(ZMod 2)⁴`. -/
private abbrev F16 := ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2

/-- The three cosets of the subgroup of nonzero cubes in the multiplicative group of the field with
`16` elements, in the coordinates of `F16`: the cubes `1, x³, x³ + x, x³ + x², x³ + x² + x + 1`,
and their multiples by `x` and by `x²`. -/
private def cubeCoset : Fin 3 → Finset F16 :=
  ![{(1, 0, 0, 0), (0, 0, 0, 1), (0, 1, 0, 1), (0, 0, 1, 1), (1, 1, 1, 1)},
    {(0, 1, 0, 0), (1, 1, 0, 0), (1, 1, 1, 0), (1, 1, 0, 1), (1, 0, 1, 1)},
    {(0, 0, 1, 0), (0, 1, 1, 0), (0, 1, 1, 1), (1, 0, 1, 0), (1, 0, 0, 1)}]

/-- The coset of the nonzero cubes containing a nonzero element of the field with `16` elements. -/
private def cubeClass (v : F16) : Fin 3 :=
  if v ∈ cubeCoset 0 then 0 else if v ∈ cubeCoset 1 then 1 else 2

/-- `R(3, 3, 3) > 16`: colouring the edge between `a ≠ b` of the complete graph on the field with
`16` elements by the coset of `a − b` modulo the nonzero cubes leaves no monochromatic triangle. -/
private theorem sixteen_lt_ramseyNumber_three_three_three :
    16 < ramseyNumber fun _ : Fin 3 ↦ 3 := by
  have hneg : ∀ v : F16, -v = v := by decide
  let C : TopEdgeLabeling F16 (Fin 3) :=
    EdgeLabeling.mk (fun x y _ ↦ cubeClass (x - y)) fun x y _ ↦ by rw [← neg_sub, hneg]
  have hclass : ∀ k d, (d ≠ 0 ∧ cubeClass d = k) ↔ d ∈ cubeCoset k := by decide
  have hC (k : Fin 3) (x y : F16) : (C.labelGraph k).Adj x y ↔ x - y ∈ cubeCoset k := by
    simp only [TopEdgeLabeling.labelGraph_adj, EdgeLabeling.get_mk, C, exists_prop,
      ← sub_ne_zero (a := x)]
    exact hclass k (x - y)
  simpa using lt_ramseyNumber_of_forall_cliqueFree C
    fun k ↦ cliqueFree_three_of_adj_iff (hC k) (by revert k; decide)

/-- `R(3, 3, 3) = 17`. -/
@[simp]
theorem ramseyNumber_three_three_three : ramseyNumber ![3, 3, 3] = 17 := by
  -- Lowering one demand to `2` gives `R(2, 3, 3) = R(3, 3) = 6` in each colour.
  have hlow (k : Fin 3) :
      ramseyNumber (Function.update (fun _ : Fin 3 ↦ 3) k (3 - 1)) = 6 := by
    rw [← ramseyNumber_subtype_ne_of_eq_two (Function.update_self ..)]
    have e : Fin 2 ≃ {j // j ≠ k} := Fintype.equivOfCardEq (by revert k; decide)
    rw [← ramseyNumber_comp_equiv _ e, ← ramseyNumber_three_three, Matrix.vec_single_eq_const,
      Matrix.vecCons_const]
    congr 1
    ext i
    simp [Function.update_of_ne (e i).property]
  have hle := ramseyNumber_add_card_le (fun _ : Fin 3 ↦ 3) fun _ ↦ by decide
  simp only [hlow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
  have h : ramseyNumber (fun _ : Fin 3 ↦ 3) = 17 :=
    le_antisymm (by omega) sixteen_lt_ramseyNumber_three_three_three
  have h3 : (fun _ : Fin 3 ↦ 3) = ![3, 3, 3] := by
    ext i
    fin_cases i <;> rfl
  rwa [h3] at h

end TauCeti
