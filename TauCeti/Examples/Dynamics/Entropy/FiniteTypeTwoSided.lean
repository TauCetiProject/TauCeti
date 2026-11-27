/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Dynamics.Entropy.FiniteType
public import TauCeti.Dynamics.Entropy.FiniteTypeTwoSided

/-!
# Worked example: the two-sided golden-mean shift

The golden-mean relation (no two consecutive `1`s) has a successor and a predecessor for every
symbol, so the two-sided golden-mean shift has the entropy `log ((1 + √5) / 2)` of the one-sided
one (`TauCeti.coverEntropy_shift_sftTwoSided`).
-/

public section

open Set Dynamics SymbolicDynamics.FullShift TauCeti Real
open scoped goldenRatio

namespace TauCeti.FiniteTypeEntropyExamples

/-- Every symbol has a predecessor for the golden-mean relation. -/
theorem goldenMean_col (j : Fin 2) : ∃ i, goldenMean i j := by
  refine ⟨0, ?_⟩
  have h := congrFun (congrFun sftTransitionMatrix_goldenMean 0) j
  fin_cases j <;> simpa [sftTransitionMatrix_apply] using h

/-- The two-sided golden-mean shift has topological entropy `log ((1 + √5) / 2)`. -/
example [UniformSpace (Fin 2)] [DiscreteUniformity (Fin 2)] :
    coverEntropy (shift (1 : ℤ)) (sftTwoSided goldenMean) = Real.log ((1 + √5) / 2) := by
  rw [coverEntropy_shift_sftTwoSided goldenMean_row goldenMean_col, spectralRadius_goldenMean,
    ENNReal.log_ofReal_of_pos goldenRatio_pos]

end TauCeti.FiniteTypeEntropyExamples
