/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Projections of a perturbed point

For a subspace `K` of a real inner product space with orthogonal projection `P`, and points
`f`, `ε`, the residual and the error of the projection of the perturbed point `f + ε` split
into the corresponding quantities for `f` and terms in `ε` alone.

## Main results

* `Submodule.norm_sub_starProjection_add_sq`: the residual expansion
  `‖(f + ε) - P (f + ε)‖² = ‖f - P f‖² + 2 ⟪f - P f, ε⟫ + ‖ε‖² - ‖P ε‖²`.
* `Submodule.norm_starProjection_add_sub_sq`: the risk expansion
  `‖P (f + ε) - f‖² = ‖f - P f‖² + ‖P ε‖²`.

Both expansions are adapted from B. Braams, `lean-CKSD` (https://github.com/bjbraams/lean-CKSD),
`CKSD/Nonparametric/GaussianProjection.lean`.
-/

public section

namespace Submodule

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (K : Submodule ℝ E)
  [K.HasOrthogonalProjection]

/-- Residual expansion for a perturbed point:
`‖(f + ε) - P (f + ε)‖² = ‖f - P f‖² + 2 ⟪f - P f, ε⟫ + ‖ε‖² - ‖P ε‖²`. -/
theorem norm_sub_starProjection_add_sq (f ε : E) :
    ‖(f + ε) - K.starProjection (f + ε)‖ ^ 2 =
      ‖f - K.starProjection f‖ ^ 2 + 2 * ⟪f - K.starProjection f, ε⟫ + ‖ε‖ ^ 2 -
        ‖K.starProjection ε‖ ^ 2 := by
  have h1 : (f + ε) - K.starProjection (f + ε) =
      (f - K.starProjection f) + (ε - K.starProjection ε) := by
    rw [map_add]; abel
  have h2 : ⟪f - K.starProjection f, K.starProjection ε⟫ = 0 :=
    starProjection_inner_eq_zero f _ (K.starProjection_apply_mem ε)
  have h3 := norm_sq_eq_add_norm_sq_starProjection ε K
  rw [K.starProjection_orthogonal_val] at h3
  rw [h1, norm_add_sq_real, inner_sub_right, h2, sub_zero]
  linarith

/-- Risk expansion for a perturbed point: `‖P (f + ε) - f‖² = ‖f - P f‖² + ‖P ε‖²`. -/
theorem norm_starProjection_add_sub_sq (f ε : E) :
    ‖K.starProjection (f + ε) - f‖ ^ 2 =
      ‖f - K.starProjection f‖ ^ 2 + ‖K.starProjection ε‖ ^ 2 := by
  have h1 : K.starProjection (f + ε) - f = K.starProjection ε - (f - K.starProjection f) := by
    rw [map_add]; abel
  have h2 : ⟪K.starProjection ε, f - K.starProjection f⟫ = 0 := by
    rw [real_inner_comm]
    exact starProjection_inner_eq_zero f _ (K.starProjection_apply_mem ε)
  rw [h1, norm_sub_sq_real, h2]; ring

end Submodule
