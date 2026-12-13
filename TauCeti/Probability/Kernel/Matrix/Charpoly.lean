/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Probability.Kernel.Matrix.Transition
import TauCeti.LinearAlgebra.Matrix.Charpoly.RankOne

/-!
# Characteristic polynomial identities for transition matrices

For a Markov kernel `κ` on a finite state space `S` with transition matrix `P` and any probability
measure `π` with stationary matrix `Π`, Brauer's rank-one shift identity states
`(X - 1) * (P - Π).charpoly = X * P.charpoly`.
-/

public section

open MeasureTheory ProbabilityTheory Polynomial
open scoped Matrix

namespace ProbabilityTheory.Kernel

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- **Brauer's identity**: for a Markov kernel `κ` and any probability measure `π` (not necessarily
stationary), `(X - 1) * χ_{P - Π} = X * χ_P`. -/
theorem charpoly_sub_stationaryMatrix (κ : Kernel S S) [IsMarkovKernel κ]
    (π : Measure S) [IsProbabilityMeasure π] :
    (X - 1) * (κ.transitionMatrix - π.stationaryMatrix).charpoly =
      X * κ.transitionMatrix.charpoly := by
  set u : S → ℝ := fun _ ↦ 1
  set v : S → ℝ := fun y ↦ -π.real {y}
  have hu : κ.transitionMatrix *ᵥ u = (1 : ℝ) • u := by simp [u]
  have hsub : κ.transitionMatrix - π.stationaryMatrix =
      κ.transitionMatrix + Matrix.vecMulVec u v := by
    ext x y
    simp [u, v, Matrix.vecMulVec_apply, sub_eq_add_neg]
  have hdot : v ⬝ᵥ u = -1 := by simp [dotProduct, u, v, Finset.sum_neg_distrib]
  have h := Matrix.charpoly_add_vecMulVec_of_mulVec_eq_smul hu v
  rw [← hsub, hdot, add_neg_cancel, map_one, C_0, sub_zero] at h
  exact h

end ProbabilityTheory.Kernel
