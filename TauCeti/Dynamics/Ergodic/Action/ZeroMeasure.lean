/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Action.Basic

/-!
# Ergodicity of actions for the zero measure

Every action is ergodic for the zero measure (`ErgodicSMul.zero_measure`,
`ErgodicVAdd.zero_measure`). For a single map this is Mathlib's `Ergodic.zero_measure`.
-/

public section

open MeasureTheory

/-- Every action is ergodic for the zero measure. -/
@[to_additive /-- Every additive action is ergodic for the zero measure. -/]
theorem ErgodicSMul.zero_measure (M X : Type*) [SMul M X] [MeasurableSpace X] :
    ErgodicSMul M X (0 : Measure X) where
  measure_preimage_smul _ _ _ := by simp
  aeconst_of_forall_preimage_smul_ae_eq _ _ := by simp
