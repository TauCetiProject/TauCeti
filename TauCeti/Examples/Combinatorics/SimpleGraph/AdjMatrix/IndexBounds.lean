/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.TriangleFree
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.Degree

/-!
# Examples of Nosal's and Hofmeister's bounds

* Nosal's bound on the triangle-free cycle `C₅`: `θ₁ = 2 ≤ √5`.
* Triangle-freeness is needed in Nosal's bound: the triangle `K₃` has `θ₁ = 2 > √3`.
* Hofmeister's bound is an equality for every regular graph.
-/

open Finset SimpleGraph

-- The cycle `C₅` is `2`-regular with `5` edges, so Nosal's bound reads `2 ≤ √5`.
example : (cycleGraph 5).largestEigenvalue = 2 ∧ #(cycleGraph 5).edgeFinset = 5 ∧
    (cycleGraph 5).largestEigenvalue ≤ √(#(cycleGraph 5).edgeFinset) := by
  have hreg : (cycleGraph 5).IsRegularOfDegree 2 := fun _ ↦ cycleGraph_degree_three_le
  have hedge : #(cycleGraph 5).edgeFinset = 5 := by
    have h := hreg.two_mul_card_edgeFinset
    simp only [Fintype.card_fin] at h
    omega
  exact ⟨by exact_mod_cast hreg.largestEigenvalue_eq, hedge,
    (TauCeti.cliqueFree_three_cycleGraph (by norm_num)).largestEigenvalue_le_sqrt⟩

-- Negative control: the triangle `K₃` has `θ₁ = 2` and `3` edges, and `2 > √3`.
example : ¬ (⊤ : SimpleGraph (Fin 3)).largestEigenvalue ≤
    √(#(⊤ : SimpleGraph (Fin 3)).edgeFinset) := by
  rw [IsRegularOfDegree.top.largestEigenvalue_eq, card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin, not_le, Real.sqrt_lt' (by norm_num)]
  norm_num [Nat.choose_two_right]

-- Hofmeister's bound is an equality for a `k`-regular graph: both sides equal `k`.
example {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hG : G.IsRegularOfDegree k) :
    √((∑ x, (G.degree x : ℝ) ^ 2) / Fintype.card V) = G.largestEigenvalue := by
  simp only [hG.degree_eq, sum_const, card_univ, nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero),
    Real.sqrt_sq (Nat.cast_nonneg k), hG.largestEigenvalue_eq]
