/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
import TauCeti.Analysis.InnerProductSpace.CompleteSquare

/-!
# Strict growth of the norm along a line

In a real inner product space `‖a + t • u‖ ^ 2 = ‖a‖ ^ 2 + 2 t ⟪a, u⟫ + t ^ 2 ‖u‖ ^ 2`, so a point
that moves along the line `a + t • u` is farther from the origin than `a` at every time `t` with the
sign of `⟪a, u⟫`. The monotone version is `TauCeti.norm_le_norm_add_smul_of_inner_nonneg`.

## Main results

* `TauCeti.norm_lt_norm_add_smul_of_mul_inner_pos`: `‖a‖ < ‖a + t • u‖` if `0 < t * ⟪a, u⟫`.
-/

public section

namespace TauCeti

variable {F : Type*} [SeminormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The norm strictly increases along an affine line at the parameters with the sign of the inner
product of the starting point with the direction. -/
theorem norm_lt_norm_add_smul_of_mul_inner_pos {a u : F} {t : ℝ} (h : 0 < t * inner ℝ a u) :
    ‖a‖ < ‖a + t • u‖ := by
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [norm_add_smul_sq_real_inner]
  nlinarith [mul_nonneg (sq_nonneg t) (sq_nonneg ‖u‖)]

end TauCeti
