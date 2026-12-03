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

/-!
# Small Ramsey numbers

This file computes the two-colour Ramsey numbers `R(3, 3) = 6`, `R(3, 4) = 9`, `R(3, 5) = 14` and
`R(4, 4) = 18`, and the three-colour number `R(3, 3, 3) = 17`, following Greenwood and Gleason.

The upper bounds come from the recurrence `R(s + 2, t + 2) ≤ R(s + 1, t + 2) + R(s + 2, t + 1)`
and its strict form for even terms (`TauCeti.Combinatorics.Ramsey.UpperBound`), starting from
`R(2, t) = t`; for three colours, from the multicolour recurrence and `R(2, 3, 3) = R(3, 3) = 6`.
The two-colour lower bounds are circulant graphs (`SimpleGraph.circulantGraph`) on `ZMod n`,
whose adjacency depends only on the difference of the two vertices:

* `R(3, 3) > 5`: the pentagon, the circulant graph on `ZMod 5` with jumps `±1`, has neither a
  triangle nor an independent set of three vertices;
* `R(3, 5) > 13`: on `ZMod 13`, the circulant graph with the nonzero cubes `±1, ±5` as jumps has no
  triangle, and its complement no clique of five vertices;
* `R(4, 4) > 17`: the Paley graph on `ZMod 17`, the circulant graph with the nonzero squares
  `±1, ±2, ±4, ±8` as jumps, has neither a clique nor an independent set of four vertices.

Then `14 ≤ R(3, 5) ≤ R(2, 5) + R(3, 4) = 5 + R(3, 4)` gives `R(3, 4) ≥ 9`. For `R(3, 3, 3) > 16`,
the edge between `a ≠ b` of the complete graph on the field with `16` elements, written as
`𝔽₂[x]/(x⁴ + x + 1)` in coordinates of `(ZMod 2)⁴`, gets the coset of `a − b` modulo the subgroup
of nonzero cubes, which has index `3`; each coset is sum-free, so no triangle is monochromatic.

In each case the colour of an edge depends only on the difference of its ends, and the absence of
monochromatic cliques is checked by translating a clique so that it contains `0`, after which the
remaining vertices and their differences all lie in one fixed finite set; this finite condition
is decided by `decide`.

## Main results

* `TauCeti.ramseyNumber_three_three`: `R(3, 3) = 6`.
* `TauCeti.ramseyNumber_three_four`: `R(3, 4) = 9`.
* `TauCeti.ramseyNumber_three_five`: `R(3, 5) = 14`.
* `TauCeti.ramseyNumber_four_four`: `R(4, 4) = 18`.
* `TauCeti.ramseyNumber_three_three_three`: `R(3, 3, 3) = 17`.

## References

* R. E. Greenwood and A. M. Gleason, *Combinatorial relations and chromatic graphs*, Canadian
  Journal of Mathematics 7 (1955), 1–7: Theorem 1 (`R(3, 3) = 6`) and §3 (`R(3, 4) = 9`,
  `R(3, 5) = 14`, `R(4, 4) = 18`, with the cubic and quadratic residue colourings) and Theorem 4
  (`R(3, 3, 3) = 17`, with the colouring by cubic cosets in the field with `16` elements).
* S. P. Radziszowski, *Small Ramsey numbers*, Electronic Journal of Combinatorics, Dynamic Survey
  DS1, Table Ia, §2.1, and §6.
-/

public section

open SimpleGraph

namespace TauCeti

section Translation

variable {A : Type*} [AddGroup A] {G : SimpleGraph A} {P : A → Prop}

/-- In a graph on an additive group whose adjacency is `P` of the difference, the differences of a
complete subgraph, translated so that its vertex `0` sits at `0`, satisfy `P`. -/
private theorem sub_sub_of_copy (hG : ∀ x y, G.Adj x y ↔ P (x - y)) {n : ℕ}
    (f : Copy (completeGraph (Fin (n + 1))) G) {i j : Fin (n + 1)} (hij : i ≠ j) :
    P ((f i - f 0) - (f j - f 0)) := by
  rw [sub_sub_sub_cancel_right, ← hG]
  simpa using f.toHom.map_adj ((top_adj _ _).2 hij)

/-- A graph on an additive group whose adjacency is `P` of the difference has no triangle if no two
elements satisfying `P` have a difference satisfying `P`. -/
private theorem cliqueFree_three_of_adj_iff (hG : ∀ x y, G.Adj x y ↔ P (x - y))
    (h : ∀ b, P b → ∀ c, P c → ¬P (c - b)) : G.CliqueFree 3 := by
  refine cliqueFree_iff_isEmpty_copy_top_fin.2 ⟨fun f ↦ ?_⟩
  have hf {i j : Fin 3} (hij : i ≠ j) := sub_sub_of_copy hG f hij
  have h0 {i : Fin 3} (hi : i ≠ 0) : P (f i - f 0) := by simpa using hf hi
  exact h _ (h0 (by decide)) _ (h0 (by decide)) (hf (i := 2) (j := 1) (by decide))

/-- A graph on an additive group whose adjacency is `P` of the difference has no clique of four
vertices if no three elements satisfying `P` have pairwise differences satisfying `P`. -/
private theorem cliqueFree_four_of_adj_iff (hG : ∀ x y, G.Adj x y ↔ P (x - y))
    (h : ∀ b, P b → ∀ c, P c → P (c - b) → ∀ d, P d → P (d - b) → ¬P (d - c)) :
    G.CliqueFree 4 := by
  refine cliqueFree_iff_isEmpty_copy_top_fin.2 ⟨fun f ↦ ?_⟩
  have hf {i j : Fin 4} (hij : i ≠ j) := sub_sub_of_copy hG f hij
  have h0 {i : Fin 4} (hi : i ≠ 0) : P (f i - f 0) := by simpa using hf hi
  exact h _ (h0 (by decide)) _ (h0 (by decide)) (hf (i := 2) (j := 1) (by decide))
    _ (h0 (by decide)) (hf (i := 3) (j := 1) (by decide)) (hf (i := 3) (j := 2) (by decide))

/-- A graph on an additive group whose adjacency is `P` of the difference has no clique of five
vertices if no four elements satisfying `P` have pairwise differences satisfying `P`. -/
private theorem cliqueFree_five_of_adj_iff (hG : ∀ x y, G.Adj x y ↔ P (x - y))
    (h : ∀ b, P b → ∀ c, P c → P (c - b) → ∀ d, P d → P (d - b) → P (d - c) →
      ∀ e, P e → P (e - b) → P (e - c) → ¬P (e - d)) :
    G.CliqueFree 5 := by
  refine cliqueFree_iff_isEmpty_copy_top_fin.2 ⟨fun f ↦ ?_⟩
  have hf {i j : Fin 5} (hij : i ≠ j) := sub_sub_of_copy hG f hij
  have h0 {i : Fin 5} (hi : i ≠ 0) : P (f i - f 0) := by simpa using hf hi
  exact h _ (h0 (by decide)) _ (h0 (by decide)) (hf (i := 2) (j := 1) (by decide))
    _ (h0 (by decide)) (hf (i := 3) (j := 1) (by decide)) (hf (i := 3) (j := 2) (by decide))
    _ (h0 (by decide)) (hf (i := 4) (j := 1) (by decide)) (hf (i := 4) (j := 2) (by decide))
    (hf (i := 4) (j := 3) (by decide))

end Translation

/-- `R(3, 3) > 5`: the pentagon, the circulant graph on `ZMod 5` with jumps `±1`, has no triangle
and no independent set of three vertices. -/
private theorem five_lt_ramseyNumber_three_three : 5 < ramseyNumber ![3, 3] := by
  let G := circulantGraph ({1} : Set (ZMod 5))
  have hG : ∀ x y, G.Adj x y ↔ x - y ∈ ({1, 4} : Finset (ZMod 5)) := by decide
  have hGc : ∀ x y, Gᶜ.Adj x y ↔ x - y ∈ ({2, 3} : Finset (ZMod 5)) := by decide
  simpa using card_lt_ramseyNumber_fin_two_iff.2 ⟨G, (cliqueFree_compl _).1
    (cliqueFree_three_of_adj_iff hGc (by decide)), cliqueFree_three_of_adj_iff hG (by decide)⟩

/-- `R(3, 3) = 6`. -/
@[simp]
theorem ramseyNumber_three_three : ramseyNumber ![3, 3] = 6 := by
  have hle := ramseyNumber_fin_two_le_add 1 1
  simp only [Nat.reduceAdd, ramseyNumber_two_left, ramseyNumber_two_right] at hle
  have := five_lt_ramseyNumber_three_three
  omega

/-- `R(3, 4) ≤ 9`, from the strict recurrence: `R(2, 4) = 4` and `R(3, 3) = 6` are both even. -/
private theorem ramseyNumber_three_four_le : ramseyNumber ![3, 4] ≤ 9 := by
  have h := ramseyNumber_fin_two_lt_add_of_even_of_even 1 2 (by simp [Nat.even_iff])
    (by simp [Nat.even_iff])
  simp only [Nat.reduceAdd, ramseyNumber_two_left, ramseyNumber_three_three] at h
  omega

/-- `R(3, 5) > 13`: on `ZMod 13`, the circulant graph whose jumps are the nonzero cubes `±1, ±5` has
no triangle, and its complement has no clique of five vertices. -/
private theorem thirteen_lt_ramseyNumber_three_five : 13 < ramseyNumber ![3, 5] := by
  let G := (circulantGraph ({1, 5} : Set (ZMod 13)))ᶜ
  have hG : ∀ x y, G.Adj x y ↔ x - y ∈ ({2, 3, 4, 6, 7, 9, 10, 11} : Finset (ZMod 13)) := by
    decide
  have hGc : ∀ x y, Gᶜ.Adj x y ↔ x - y ∈ ({1, 5, 8, 12} : Finset (ZMod 13)) := by decide
  simpa using card_lt_ramseyNumber_fin_two_iff.2 ⟨G, (cliqueFree_compl _).1
    (cliqueFree_three_of_adj_iff hGc (by decide)), cliqueFree_five_of_adj_iff hG (by decide)⟩

/-- `R(3, 5) = 14`. -/
@[simp]
theorem ramseyNumber_three_five : ramseyNumber ![3, 5] = 14 := by
  have hle := ramseyNumber_fin_two_le_add 1 3
  simp only [Nat.reduceAdd, ramseyNumber_two_left] at hle
  have := ramseyNumber_three_four_le
  have := thirteen_lt_ramseyNumber_three_five
  omega

/-- `R(3, 4) = 9`. -/
@[simp]
theorem ramseyNumber_three_four : ramseyNumber ![3, 4] = 9 := by
  have hle := ramseyNumber_fin_two_le_add 1 3
  simp only [Nat.reduceAdd, ramseyNumber_two_left, ramseyNumber_three_five] at hle
  have := ramseyNumber_three_four_le
  omega

/-- `R(4, 4) > 17`: the Paley graph on `ZMod 17`, the circulant graph whose jumps are the nonzero
squares `±1, ±2, ±4, ±8`, has neither a clique nor an independent set of four vertices. -/
private theorem seventeen_lt_ramseyNumber_four_four : 17 < ramseyNumber ![4, 4] := by
  let G := circulantGraph ({1, 2, 4, 8} : Set (ZMod 17))
  have hG : ∀ x y, G.Adj x y ↔ x - y ∈ ({1, 2, 4, 8, 9, 13, 15, 16} : Finset (ZMod 17)) := by
    decide
  have hGc : ∀ x y, Gᶜ.Adj x y ↔ x - y ∈ ({3, 5, 6, 7, 10, 11, 12, 14} : Finset (ZMod 17)) := by
    decide
  simpa using card_lt_ramseyNumber_fin_two_iff.2 ⟨G, (cliqueFree_compl _).1
    (cliqueFree_four_of_adj_iff hGc (by decide)), cliqueFree_four_of_adj_iff hG (by decide)⟩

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
  simpa using card_lt_ramseyNumber_iff.2
    ⟨C, fun k ↦ cliqueFree_three_of_adj_iff (hC k) (by revert k; decide)⟩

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
