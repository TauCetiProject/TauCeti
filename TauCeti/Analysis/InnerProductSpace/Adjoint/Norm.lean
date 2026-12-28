/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Norms of adjoints given by their defining property

Between Hilbert spaces, an operator `T` and its adjoint have the same norm
(`ContinuousLinearMap.adjoint` is an isometry), and `‖T‖² = ‖T† T‖`
(`ContinuousLinearMap.norm_adjoint_comp_self`). Between inner product spaces that need not be
complete `T` may have no adjoint. This file proves the same two facts for operators that are related
to `T` as `T†` and `T† T` would be.

## Main declarations

* `ContinuousLinearMap.norm_eq_of_inner_eq`: if `⟪S y, x⟫ = ⟪y, T x⟫` for all `x` and `y`, then
  `‖S‖ = ‖T‖`.
* `ContinuousLinearMap.norm_sq_eq_of_inner_eq`: if `⟪T x, T y⟫ = ⟪x, S y⟫` for all `x` and `y`,
  then `‖T‖² = ‖S‖`.
-/

public section

open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- An operator `S` that satisfies the defining property `⟪S y, x⟫ = ⟪y, T x⟫` of the adjoint of `T`
has the norm of `T`. The spaces need not be complete. -/
theorem norm_eq_of_inner_eq {T : E →L[𝕜] F} {S : F →L[𝕜] E}
    (h : ∀ x y, ⟪S y, x⟫_𝕜 = ⟪y, T x⟫_𝕜) : ‖S‖ = ‖T‖ := by
  refine le_antisymm (opNorm_le_of_re_inner_le (norm_nonneg _) fun y x hy hx => ?_)
    (opNorm_le_of_re_inner_le (norm_nonneg _) fun x y hx hy => ?_)
  · rw [h]
    exact (re_inner_le_norm _ _).trans (by simpa [hy] using T.unit_le_opNorm x hx.le)
  · rw [inner_re_symm, ← h]
    exact (re_inner_le_norm _ _).trans (by simpa [hx] using S.unit_le_opNorm y hy.le)

/-- The C⋆-identity `‖T‖² = ‖T† T‖` for an operator `S` that satisfies the defining property
`⟪T x, T y⟫ = ⟪x, S y⟫` of `T† T`. The spaces need not be complete. -/
theorem norm_sq_eq_of_inner_eq {T : E →L[𝕜] F} {S : E →L[𝕜] E}
    (h : ∀ x y, ⟪T x, T y⟫_𝕜 = ⟪x, S y⟫_𝕜) : ‖T‖ ^ 2 = ‖S‖ := by
  refine le_antisymm ?_ (opNorm_le_of_re_inner_le (sq_nonneg _) fun x y hx hy => ?_)
  · rw [← Real.le_sqrt (norm_nonneg _) (norm_nonneg _)]
    refine opNorm_le_of_unit_norm (Real.sqrt_nonneg _) fun x hx => Real.le_sqrt_of_sq_le ?_
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), h]
    exact (re_inner_le_norm _ _).trans (by simpa [hx] using S.unit_le_opNorm x hx.le)
  · rw [inner_re_symm, ← h, sq]
    exact (re_inner_le_norm _ _).trans <| mul_le_mul (T.unit_le_opNorm y hy.le)
      (T.unit_le_opNorm x hx.le) (norm_nonneg _) (norm_nonneg _)

end ContinuousLinearMap
