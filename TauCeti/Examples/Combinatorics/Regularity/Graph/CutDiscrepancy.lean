/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Regularity.Graph.CutDiscrepancy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.Linarith

/-!
# Regression examples: the cut discrepancy of the four-cycle

The four-cycle `0 - 1 - 2 - 3 - 0` is the complete bipartite graph between `{0, 2}` and `{1, 3}`.
These examples compute its cut discrepancy `SimpleGraph.cutDiscrepancy`, through public statements
only, and check that it is count-scaled.

* Over the bipartition into `{0, 2}` and `{1, 3}` the stepped prediction is exact on every
  rectangle, so the cut discrepancy is `0`.
* Over the partition into one part, whose density is `8 / 16 = 1 / 2`, the cut discrepancy is
  `2 = |V|² / 8`, attained at the rectangle `({0, 2}, {1, 3})`, which carries `4` edges against a
  prediction of `2`. The normalized cut norm of the same deviation would be `2 / 4² = 1 / 8`.
-/

open Finset SimpleGraph

public section

namespace TauCeti.Examples.CutDiscrepancy

/-- The bipartition of the four-cycle into its two color classes `{0, 2}` and `{1, 3}`. -/
def colorClasses : Finpartition (univ : Finset (Fin 4)) where
  parts := {{0, 2}, {1, 3}}
  supIndep := (Finset.supIndep_pair (by decide)).2 (by decide)
  sup_parts := by decide
  bot_notMem := by decide

/-- The bipartition of the four-cycle into its color classes predicts every rectangle count
exactly. -/
theorem cutDiscrepancy_cycleGraph_four_colorClasses :
    (cycleGraph 4).cutDiscrepancy colorClasses = 0 := by
  refine le_antisymm (cutDiscrepancy_le_iff.2 fun A B ↦ ?_) (cutDiscrepancy_nonneg _ _)
  -- Every edge joins the two color classes, so a rectangle carries exactly the pairs of its
  -- sides lying in different classes; decided over all `16²` rectangles.
  have hcount : ∀ A B : Finset (Fin 4), #((cycleGraph 4).interedges A B) =
      #(A ∩ {0, 2}) * #(B ∩ {1, 3}) + #(A ∩ {1, 3}) * #(B ∩ {0, 2}) := by
    decide
  have hEE : #((cycleGraph 4).interedges {0, 2} {0, 2}) = 0 := by decide
  have hEO : #((cycleGraph 4).interedges {0, 2} {1, 3}) = 4 := by decide
  have hOE : #((cycleGraph 4).interedges {1, 3} {0, 2}) = 4 := by decide
  have hOO : #((cycleGraph 4).interedges {1, 3} {1, 3}) = 0 := by decide
  have hE : #({0, 2} : Finset (Fin 4)) = 2 := by decide
  have hO : #({1, 3} : Finset (Fin 4)) = 2 := by decide
  rw [steppedCount_def, colorClasses, sum_pair (by decide), sum_pair (by decide),
    sum_pair (by decide), edgeDensity_def, edgeDensity_def, edgeDensity_def, edgeDensity_def,
    hEE, hEO, hOE, hOO, hE, hO, hcount A B]
  norm_num

/-- The partition of the four-cycle into one part has cut discrepancy `2`. -/
theorem cutDiscrepancy_cycleGraph_four_top : (cycleGraph 4).cutDiscrepancy ⊤ = 2 := by
  have hdens : ((cycleGraph 4).edgeDensity univ univ : ℝ) = 1 / 2 := by
    have h : #((cycleGraph 4).interedges univ univ) = 8 := by decide
    rw [edgeDensity_def, h, card_univ, Fintype.card_fin]
    norm_num
  refine le_antisymm (cutDiscrepancy_le_iff.2 fun A B ↦ ?_) ?_
  · -- Every rectangle deviates by at most `2` from half its size; decided over all `16²`
    -- rectangles in natural numbers.
    have hcount : ∀ A B : Finset (Fin 4),
        2 * #((cycleGraph 4).interedges A B) ≤ #A * #B + 4 ∧
          #A * #B ≤ 2 * #((cycleGraph 4).interedges A B) + 4 := by
      decide
    obtain ⟨h₁, h₂⟩ := hcount A B
    have h₁' : (2 * #((cycleGraph 4).interedges A B) : ℝ) ≤ #A * #B + 4 := mod_cast h₁
    have h₂' : (#A * #B : ℝ) ≤ 2 * #((cycleGraph 4).interedges A B) + 4 := mod_cast h₂
    rw [steppedCount_top, hdens, abs_sub_le_iff]
    constructor <;> linarith
  · -- The rectangle between the two color classes carries `4` edges against a prediction of `2`.
    have h := (cycleGraph 4).abs_card_interedges_sub_steppedCount_le_cutDiscrepancy ⊤ {0, 2} {1, 3}
    have hEO : #((cycleGraph 4).interedges {0, 2} {1, 3}) = 4 := by decide
    have hE : #({0, 2} : Finset (Fin 4)) = 2 := by decide
    have hO : #({1, 3} : Finset (Fin 4)) = 2 := by decide
    rw [steppedCount_top, hdens, hEO, hE, hO] at h
    norm_num at h
    exact h

end TauCeti.Examples.CutDiscrepancy
