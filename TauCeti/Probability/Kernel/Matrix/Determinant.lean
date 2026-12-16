/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Kernel.Matrix.Transition
import TauCeti.LinearAlgebra.Matrix.Permutation
import TauCeti.LinearAlgebra.Matrix.Stochastic

/-!
# Determinants of transition matrices

A finite Markov kernel has `|κ.transitionMatrix.det| = 1` if and only if it moves
deterministically by a permutation of the state space
(`ProbabilityTheory.Kernel.abs_det_transitionMatrix_eq_one_iff`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace ProbabilityTheory.Kernel

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- A finite Markov kernel has `|P.det| = 1` if and only if it moves deterministically by a
permutation of the state space. -/
theorem abs_det_transitionMatrix_eq_one_iff (κ : Kernel S S) [IsMarkovKernel κ] :
    |κ.transitionMatrix.det| = 1 ↔ ∃ σ : Equiv.Perm S, ∀ x, κ x {σ x} = 1 := by
  rw [Matrix.abs_det_eq_one_iff_exists_permMatrix_of_mem_rowStochastic
    κ.transitionMatrix_mem_rowStochastic]
  refine ⟨fun ⟨σ, hσ⟩ ↦ ⟨σ, fun x ↦ ?_⟩,
    fun ⟨σ, hσ⟩ ↦ ⟨σ, transitionMatrix_eq_permMatrix_of_forall_apply_singleton_eq_one κ hσ⟩⟩
  have hP1 : κ.transitionMatrix x (σ x) = 1 := by
    simpa [Equiv.Perm.permMatrix_apply] using
      congrFun (congrFun hσ x) (σ x)
  rw [← ENNReal.toReal_eq_one_iff]
  simpa [transitionMatrix_apply, measureReal_def] using hP1

end ProbabilityTheory.Kernel
