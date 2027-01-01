/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional

/-!
# Euclidean norm bounds for finite-dimensional seminormed spaces

Applying `toEuclidean` to the separation quotient gives a linear map whose pullback norm
bounds the original seminorm above and below up to a common factor.
-/

public section

namespace TauCeti

/-- A linear map to a Euclidean space whose norm is equivalent to that of `E`, with one constant for
both bounds. -/
theorem exists_euclidean_norm_le (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : ∃ (n : ℕ) (T : E →L[ℝ] EuclideanSpace ℝ (Fin n)),
      ∃ M > 0, (∀ z, ‖z‖ ≤ M * ‖T z‖) ∧ ‖T‖ ≤ M := by
  let e := toEuclidean (E := SeparationQuotient E)
  let T := e.toContinuousLinearMap ∘L SeparationQuotient.mkCLM ℝ E
  have h1 := norm_nonneg e.symm.toContinuousLinearMap
  have h2 := norm_nonneg T
  refine ⟨_, T, 1 + ‖e.symm.toContinuousLinearMap‖ + ‖T‖, by positivity, fun z ↦ ?_, by linarith⟩
  simpa [T] using e.symm.toContinuousLinearMap.le_of_opNorm_le (by linarith) (T z)

end TauCeti
