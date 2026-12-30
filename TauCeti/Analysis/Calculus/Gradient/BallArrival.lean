/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Gradient.CylinderArrival

/-!
# Arrival time equation for a shrinking ball

The quadratic profile of a shrinking round ball satisfies the classical arrival time
equation away from the centre. We express divergence as the trace of the Fréchet derivative.
-/

public section

namespace TauCeti

open scoped Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Off the centre, the shrinking ball profile solves
`‖∇u‖ div (∇u / ‖∇u‖) = -1` in ambient dimension `n + 1`. -/
theorem ball_arrival_time_equation {n : ℕ} (hn : n ≠ 0) (hd : Module.finrank ℝ E = n + 1)
    (R : ℝ) {x : E} (hx : x ≠ 0) :
    let u : E → ℝ := fun y => (R ^ 2 - ‖y‖ ^ 2) / (2 * n)
    ‖∇ u x‖ * LinearMap.trace ℝ E (fderiv ℝ (fun y => NormedSpace.normalize (∇ u y)) x) = -1 := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by rw [hd]; exact n.succ_pos)
  simpa [Submodule.starProjection_top] using
    (⊤ : Submodule ℝ E).cylinder_arrival_time_equation hn (by simpa using hd) R
      (x := x) (by simpa [Submodule.starProjection_top] using hx)

end TauCeti
