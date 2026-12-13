/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Set
public import Mathlib.Basic.NNReal.Defs

/-!
# Pointwise scaling of sets of nonnegative reals

`NNReal.sInf_smul` gives the infimum of a scaled set, including the empty set and zero scalar.
-/

public section

open scoped NNReal Pointwise

namespace NNReal

/-- Scaling a set of nonnegative reals scales its infimum, including for the zero scalar.
This is the nonnegative-real counterpart of `Real.sInf_smul_of_nonneg`. -/
theorem sInf_smul (a : ℝ≥0) (t : Set ℝ≥0) : sInf (a • t) = a • sInf t := by
  obtain rfl | ht := t.eq_empty_or_nonempty
  · rw [Set.smul_set_empty, sInf_empty, smul_zero]
  obtain rfl | ha := eq_zero_or_pos a
  · rw [Set.zero_smul_set ht, zero_smul]
    exact csInf_singleton 0
  exact ((OrderIso.smulRight ha).map_csInf' ht (OrderBot.bddBelow t)).symm

end NNReal
