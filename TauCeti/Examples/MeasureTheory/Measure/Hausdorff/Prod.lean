/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.MeasureTheory.Measure.Hausdorff.Prod
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.CantorSet

/-!
# Hausdorff dimensions of some products

The Cantor dust `C ×ˢ C`, for the middle-thirds Cantor set `C`, has dimension
`2 log 2 / log 3 ≈ 1.26`, and `[0, 1] ×ˢ C` has dimension `1 + log 2 / log 3`: the Cantor set has
equal Hausdorff and upper box-counting dimensions, so the dimensions add. The lower product
inequality fails when one factor is empty and the other has positive dimension.
-/

open Set TauCeti
open scoped ENNReal

example : dimH (cantorSet ×ˢ cantorSet) = ENNReal.ofReal (2 * Real.log 2 / Real.log 3) := by
  have h : 0 ≤ Real.log 2 / Real.log 3 := by positivity
  rw [isCompact_cantorSet.isSigmaCompact.dimH_prod_eq_add isCompact_cantorSet.isSigmaCompact
    ⟨0, zero_mem_cantorSet⟩ ⟨0, zero_mem_cantorSet⟩
    (upperBoxDim_cantorSet.trans dimH_cantorSet.symm), dimH_cantorSet, ← ENNReal.ofReal_add h h]
  ring_nf

example : dimH (Icc (0 : ℝ) 1 ×ˢ cantorSet) = 1 + ENNReal.ofReal (Real.log 2 / Real.log 3) := by
  have h : dimH (Icc (0 : ℝ) 1) = 1 := by
    simpa using Real.dimH_of_nonempty_interior (s := Icc (0 : ℝ) 1) (by simp)
  rw [isCompact_Icc.isSigmaCompact.dimH_prod_eq_add isCompact_cantorSet.isSigmaCompact
    (nonempty_Icc.2 zero_le_one) ⟨0, zero_mem_cantorSet⟩
    (upperBoxDim_cantorSet.trans dimH_cantorSet.symm), dimH_cantorSet, h]

example : ¬dimH (∅ : Set ℝ) + dimH (univ : Set ℝ) ≤ dimH ((∅ : Set ℝ) ×ˢ (univ : Set ℝ)) := by
  simp [Real.dimH_univ]
