/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CoboundaryExpansion.FinThree
public import TauCeti.GroupTheory.Perm.FinThree.WeightedWord
public import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic.NormNum

/-!
# Pinning a gauge can increase the minimum cost

Place the transposition `(1 2)` on the edge from `0` to `2` of a filled triangle and the
identity elsewhere. In the weighted word norm the defect is two. The constant gauge
`(0 1 2)` conjugates the holonomy to `(0 1)`, reducing the defect to one.

The minimum cost is also one. Pinning the gauge to the identity at vertex `0` raises
that minimum to two. With the moved-point norm the gauge distance is two, and
`Cochain.iInf_cost_apply_eq_one` gives the same value under pinning.
-/

public section

namespace TauCeti.Sym3

open Equiv Equiv.Perm TwoComplex Cochain

private theorem holonomy_singleEdge_swap :
    (singleEdge (complete (Fin 3)) 0 2 (swap (1 : Fin 3) 2)).holonomy 0 1 2 = swap 1 2 := by
  rw [← inv_holonomy]
  simp

/-- The single edge labelled by `(1 2)` gives defect two in the weighted word norm. -/
theorem defect_singleEdge_swap_weightedWordNormFinThree :
    (singleEdge (complete (Fin 3)) 0 2 (swap (1 : Fin 3) 2)).defect weightedWordNormFinThree =
      2 := by
  rw [defect_complete_fin_three, holonomy_singleEdge_swap]
  simp +decide

/-- After applying the constant gauge `(0 1 2)` the same cochain has defect one. -/
theorem defect_finRotate_smul_singleEdge_swap_weightedWordNormFinThree :
    ((fun _ : Fin 3 => finRotate 3) •
      singleEdge (complete (Fin 3)) 0 2 (swap 1 2)).defect weightedWordNormFinThree = 1 := by
  rw [defect_complete_fin_three, holonomy_smul_complete, holonomy_singleEdge_swap]
  simp +decide

/-- In the weighted word norm, the single edge labelled by `(1 2)` has gauge distance one. -/
theorem gaugeDist_singleEdge_swap_weightedWordNormFinThree :
    (singleEdge (complete (Fin 3)) 0 2 (swap (1 : Fin 3) 2)).gaugeDist weightedWordNormFinThree =
      1 := by
  rw [gaugeDist_complete_fin_three, holonomy_singleEdge_swap, iInf]
  apply IsLeast.csInf_eq
  constructor
  · exact ⟨finRotate 3, by simp +decide⟩
  · rintro _ ⟨g, rfl⟩
    dsimp only
    have h : g⁻¹ * swap 1 2 * g ≠ 1 := by
      simpa using (conj_eq_one_iff (a := g⁻¹) (b := swap 1 2)).not.mpr (by decide)
    rw [weightedWordNormFinThree_apply, ite_eq_right h]
    split_ifs <;> norm_num

/-- Among gauges pinned to the identity at `0`, the minimum cost is two in the weighted
word norm. -/
theorem isLeast_cost_apply_eq_one_singleEdge_swap_weightedWordNormFinThree :
    IsLeast (Set.range fun β : {β : Fin 3 → Perm (Fin 3) // β 0 = 1} =>
      (singleEdge (complete (Fin 3)) 0 2 (swap 1 2)).cost weightedWordNormFinThree β.val) 2 := by
  simpa +decide [holonomy_singleEdge_swap] using
    (singleEdge (complete (Fin 3)) 0 2 (swap 1 2)).isLeast_cost_apply_eq_complete_fin_three
      weightedWordNormFinThree 0 1

/-- For the moved-point norm the gauge distance is two. -/
theorem gaugeDist_singleEdge_swap_movedNorm :
    (singleEdge (complete (Fin 3)) 0 2 (swap (1 : Fin 3) 2)).gaugeDist (movedNorm (Fin 3)) =
      2 := by
  rw [← iInf_cost_apply_eq_one isConjInvariant_movedNorm _ 0,
    iInf_cost_apply_eq_one_eq_defect_complete_fin_three, defect_complete_fin_three,
    holonomy_singleEdge_swap]
  exact (swap_isSwap_iff.mpr (by decide : (1 : Fin 3) ≠ 2)).movedNorm

end TauCeti.Sym3
