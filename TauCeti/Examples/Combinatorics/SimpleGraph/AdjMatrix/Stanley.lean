/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Combinatorics.SimpleGraph.Hasse
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Stanley

/-!
# Examples of Stanley's bound

This file checks `SimpleGraph.largestEigenvalue_le_stanley` on three graphs:

* `K₄`, where the equality case with `s = univ` gives `θ₁ = (√49 - 1) / 2 = 3`;
* the edgeless graph on `Fin 3`, where the equality case with `s = ∅` gives `θ₁ = 0`;
* the path on three vertices, a negative control: it is not a complete graph together with
  isolated vertices, so the bound is strict.
-/

open Finset SimpleGraph

-- `K₄` has `m = 6` edges and is the complete graph on `univ`, so the equality case of Stanley's
-- bound gives `θ₁ = (√(8 · 6 + 1) - 1) / 2 = 3`.
example : (⊤ : SimpleGraph (Fin 4)).largestEigenvalue = 3 := by
  have h := (largestEigenvalue_le_stanley (⊤ : SimpleGraph (Fin 4))).2.2 ⟨univ, fun x y ↦ by simp⟩
  have h49 : (8 * ((Nat.choose 4 2 : ℕ) : ℝ) + 1) = 7 ^ 2 := by norm_num [Nat.choose]
  rw [h, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, h49,
    Real.sqrt_sq (by norm_num)]
  norm_num

-- The edgeless graph is the complete graph on `∅` together with isolated vertices, so the
-- equality case gives `θ₁ = (√(8 · 0 + 1) - 1) / 2 = 0`.
example : (⊥ : SimpleGraph (Fin 3)).largestEigenvalue = 0 := by
  rw [(largestEigenvalue_le_stanley (⊥ : SimpleGraph (Fin 3))).2.2 ⟨∅, fun x y ↦ by simp⟩]
  convert (show (√(8 * ((0 : ℕ) : ℝ) + 1) - 1) / 2 = 0 by simp)
  -- The theorem uses the edge set instance `fintypeEdgeSet`; `convert` identifies it with
  -- `fintypeEdgeSetBot`, for which `simp` knows that `⊥` has no edges.
  convert (by simp : #(⊥ : SimpleGraph (Fin 3)).edgeFinset = 0)

-- Negative control: in the path `0 - 1 - 2` the vertices `0` and `2` have degree `1` but are not
-- adjacent, so no set `s` works and the bound is strict.
example : (pathGraph 3).largestEigenvalue <
    (√(8 * (pathGraph 3).edgeFinset.card + 1) - 1) / 2 := by
  refine (largestEigenvalue_le_stanley _).1.lt_of_ne fun h ↦ ?_
  obtain ⟨s, hs⟩ := (largestEigenvalue_le_stanley _).2.1 h
  have h01 := (hs 0 1).1 (by simp [pathGraph_adj])
  have h12 := (hs 1 2).1 (by simp [pathGraph_adj])
  have h02 : ¬(pathGraph 3).Adj 0 2 := by simp [pathGraph_adj]
  exact h02 ((hs 0 2).2 ⟨by decide, h01.2.1, h12.2.2⟩)
