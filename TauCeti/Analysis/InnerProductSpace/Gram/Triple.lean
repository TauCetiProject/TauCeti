/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.PosDef

/-!
# Gram determinants of triples

The Gram determinant of three vectors of a real inner product space, the squared volume of the
parallelepiped that they span, and the inequality that it is nonnegative. The case of two vectors is
in `TauCeti.Analysis.InnerProductSpace.Gram.Pair`.

## Main results

* `Matrix.real_det_gram_fin_three`: the formula for the determinant.
* `TauCeti.inner_sq_mul_norm_sq_add_le`: the determinant is nonnegative, written out.
-/

public section

open scoped RealInnerProductSpace

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Matrix

/-- The Gram determinant of three vectors in a real inner product space. -/
theorem real_det_gram_fin_three (u v w : E) :
    (gram ℝ ![u, v, w]).det = ‖u‖ ^ 2 * ‖v‖ ^ 2 * ‖w‖ ^ 2 + 2 * (⟪u, v⟫ * ⟪u, w⟫ * ⟪v, w⟫) -
      (⟪u, v⟫ ^ 2 * ‖w‖ ^ 2 + ⟪u, w⟫ ^ 2 * ‖v‖ ^ 2 + ⟪v, w⟫ ^ 2 * ‖u‖ ^ 2) := by
  simp [det_fin_three, gram_apply, real_inner_comm u v, real_inner_comm u w, real_inner_comm v w]
  ring

end Matrix

namespace TauCeti

/-- The Gram determinant of three vectors is nonnegative. -/
theorem inner_sq_mul_norm_sq_add_le (u v w : E) :
    ⟪u, v⟫ ^ 2 * ‖w‖ ^ 2 + ⟪u, w⟫ ^ 2 * ‖v‖ ^ 2 + ⟪v, w⟫ ^ 2 * ‖u‖ ^ 2 ≤
      ‖u‖ ^ 2 * ‖v‖ ^ 2 * ‖w‖ ^ 2 + 2 * (⟪u, v⟫ * ⟪u, w⟫ * ⟪v, w⟫) := by
  have h := (Matrix.posSemidef_gram ℝ ![u, v, w]).det_nonneg
  rwa [Matrix.real_det_gram_fin_three, sub_nonneg] at h

end TauCeti
