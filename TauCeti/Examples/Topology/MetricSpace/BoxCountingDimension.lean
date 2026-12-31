/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Topology.Instances.Real.Lemmas
import TauCeti.Analysis.Normed.Module.BoxCountingDimension

/-!
# The rationals in `[0, 1]` and box-counting dimension

The set `ℚ ∩ [0, 1]` is countable, so its Hausdorff dimension is `0`, while its closure is
`[0, 1]`, so both of its box-counting dimensions equal `1`.
-/

open Set TauCeti

example :
    lowerBoxDim (Icc (0 : ℝ) 1 ∩ range Rat.cast) = 1 ∧
      upperBoxDim (Icc (0 : ℝ) 1 ∩ range Rat.cast) = 1 ∧
      dimH (Icc (0 : ℝ) 1 ∩ range Rat.cast) = 0 := by
  have hcl : closure (Icc (0 : ℝ) 1 ∩ range Rat.cast) = Icc 0 1 := by
    rw [closure_ordConnected_inter_rat ordConnected_Icc
      ⟨0, left_mem_Icc.2 zero_le_one, 1, right_mem_Icc.2 zero_le_one, zero_ne_one⟩,
      isClosed_Icc.closure_eq]
  refine ⟨?_, ?_, ?_⟩
  · rw [← lowerBoxDim_closure, hcl, Real.lowerBoxDim_Icc zero_lt_one]
  · rw [← upperBoxDim_closure, hcl, Real.upperBoxDim_Icc zero_lt_one]
  · exact ((countable_range Rat.cast).mono inter_subset_right).dimH_zero
