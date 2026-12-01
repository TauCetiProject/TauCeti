/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Dynamics.Entropy.FiniteType
public import TauCeti.Dynamics.Entropy.FiniteType.TwoSided

/-!
# Worked examples: two-sided subshifts of finite type

The two-sided golden-mean shift (no two consecutive `1`s) has the entropy `log ((1 + √5) / 2)` of
the one-sided one (`TauCeti.coverEntropy_shift_sftTwoSided`). The formula also applies to the
dead-start relation, in which the symbol `1` has no predecessor: its two-sided subshift is the
single configuration `…, 0, 0, …`.
-/

public section

open Set Dynamics SymbolicDynamics.FullShift TauCeti Real
open scoped goldenRatio

namespace TauCeti.FiniteTypeEntropyExamples

/-- The two-sided golden-mean shift has topological entropy `log ((1 + √5) / 2)`. -/
example [UniformSpace (Fin 2)] [DiscreteUniformity (Fin 2)] :
    coverEntropy (shift (1 : ℤ)) (sftTwoSided goldenMean) = Real.log ((1 + √5) / 2) := by
  rw [coverEntropy_shift_sftTwoSided, spectralRadius_goldenMean,
    ENNReal.log_ofReal_of_pos goldenRatio_pos]

/-- The dead-start relation: every symbol may be followed by `0` only. -/
def deadStart (_i j : Fin 2) : Bool :=
  j == 0

/-- The symbol `1` has no predecessor for the dead-start relation. -/
theorem not_exists_deadStart_one : ¬ ∃ i, deadStart i 1 := by
  simp [deadStart]

/-- The two-sided dead-start subshift is the single configuration `…, 0, 0, …`. -/
theorem sftTwoSided_deadStart : sftTwoSided deadStart = {fun _ ↦ 0} := by
  ext x
  simp only [mem_sftTwoSided, deadStart, beq_iff_eq, mem_singleton_iff, funext_iff]
  exact ⟨fun h k ↦ by simpa using h (k - 1), fun h k ↦ h (k + 1)⟩

/-- The transition matrix of the dead-start relation is `!![1, 0; 1, 0]`. -/
theorem sftTransitionMatrix_deadStart : sftTransitionMatrix ℝ deadStart = !![1, 0; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [deadStart]

/-- **Check.** The two-sided entropy formula applies to the dead-start relation, although `1` has
no predecessor: the entropy of the single configuration `…, 0, 0, …` is `log` of the spectral
radius of `!![1, 0; 1, 0]`. -/
example [UniformSpace (Fin 2)] [DiscreteUniformity (Fin 2)] :
    coverEntropy (shift (1 : ℤ)) ({fun _ ↦ 0} : Set (ℤ → Fin 2)) =
      ENNReal.log (spectralRadius ℝ !![(1 : ℝ), 0; 1, 0]) := by
  rw [← sftTwoSided_deadStart, coverEntropy_shift_sftTwoSided, sftTransitionMatrix_deadStart]

end TauCeti.FiniteTypeEntropyExamples
