/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Cauchy–Schwarz with a relative norm bound

A linear bound on the norm of a residual gives a quadratic bound on its pairing with the step.
-/

public section

namespace TauCeti

/-- If `‖a‖ ≤ c * ‖q‖`, then Cauchy–Schwarz bounds the pairing by `c * ‖q‖²`. -/
theorem norm_inner_le_mul_norm_sq_of_norm_le {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E] {a q : E} {c : ℝ}
    (h : ‖a‖ ≤ c * ‖q‖) : ‖inner 𝕜 a q‖ ≤ c * ‖q‖ ^ 2 := by
  rw [sq, ← mul_assoc]
  exact (norm_inner_le_norm a q).trans (mul_le_mul_of_nonneg_right h (norm_nonneg q))

end TauCeti
