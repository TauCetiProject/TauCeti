/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import TauCeti.Algebra.Ring.CayleyChart

/-!
# Cayley transform of operators with nonpositive numerical range

For a bounded operator `A : E →L[𝕜] E` on a real or complex inner product space `E`
(`[RCLike 𝕜]`) with nonpositive numerical range (`∀ x, RCLike.re ⟪A x, x⟫_𝕜 ≤ 0`), the Cayley
transform `TauCeti.cayleyCoord (1 : E →L[𝕜] E) (-A) = (1 + A) * Ring.inverse (1 - A)` is a
contraction (`‖TauCeti.cayleyCoord 1 (-A)‖ ≤ 1`).

## Main statements

* `ContinuousLinearMap.norm_cayleyCoord_one_neg_le_one_of_re_inner_nonpos`: the Cayley transform
  `TauCeti.cayleyCoord 1 (-A)` is a contraction.

## References

* J. von Neumann, *Eine Spektraltheorie für allgemeine Operatoren eines unitären Raumes*,
  Math. Nachr. **4** (1951), 258–281.
-/

public section

namespace ContinuousLinearMap

open TauCeti
open scoped InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The Cayley transform `TauCeti.cayleyCoord 1 (-A) = (1 + A) * Ring.inverse (1 - A)` of a
bounded operator `A` on a real or complex inner product space with nonpositive numerical range
(`∀ x, RCLike.re ⟪A x, x⟫_𝕜 ≤ 0`) is a contraction. -/
theorem norm_cayleyCoord_one_neg_le_one_of_re_inner_nonpos {A : E →L[𝕜] E}
    (hA : ∀ x : E, RCLike.re ⟪A x, x⟫_𝕜 ≤ 0) :
    ‖cayleyCoord (1 : E →L[𝕜] E) (-A)‖ ≤ 1 := by
  by_cases hu : IsUnit ((1 : E →L[𝕜] E) - A)
  · refine opNorm_le_bound _ zero_le_one fun y => ?_
    rw [one_mul]
    set x : E := Ring.inverse ((1 : E →L[𝕜] E) - A) y
    have hxy : ((1 : E →L[𝕜] E) - A) x = y := by
      rw [← comp_apply, ← mul_def, Ring.mul_inverse_cancel _ hu, one_def, id_apply]
    have hVy : cayleyCoord (1 : E →L[𝕜] E) (-A) y = ((1 : E →L[𝕜] E) + A) x := by
      rw [cayleyCoord_neg, mul_def, comp_apply]
    rw [hVy, ← hxy]
    have hadd : ‖((1 : E →L[𝕜] E) + A) x‖ ^ 2 =
        ‖x‖ ^ 2 + 2 * RCLike.re ⟪A x, x⟫_𝕜 + ‖A x‖ ^ 2 := by
      have h := norm_add_sq (𝕜 := 𝕜) (A x) x
      rw [add_apply, one_def, id_apply, add_comm]
      linarith
    have hsub : ‖((1 : E →L[𝕜] E) - A) x‖ ^ 2 =
        ‖x‖ ^ 2 - 2 * RCLike.re ⟪A x, x⟫_𝕜 + ‖A x‖ ^ 2 := by
      have h := norm_sub_sq (𝕜 := 𝕜) (A x) x
      rw [sub_apply, one_def, id_apply, norm_sub_rev]
      linarith
    have hsq : ‖((1 : E →L[𝕜] E) + A) x‖ ^ 2 ≤ ‖((1 : E →L[𝕜] E) - A) x‖ ^ 2 := by
      linarith [hA x]
    nlinarith [norm_nonneg (((1 : E →L[𝕜] E) + A) x), norm_nonneg (((1 : E →L[𝕜] E) - A) x)]
  · rw [cayleyCoord_neg, Ring.inverse_non_unit _ hu, mul_zero, norm_zero]
    exact zero_le_one

end ContinuousLinearMap
