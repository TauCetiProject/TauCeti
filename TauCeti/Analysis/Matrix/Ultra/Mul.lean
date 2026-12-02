/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Group.Ultra

/-!
# Sup-norm bounds for matrix–vector products over ultrametric rings

Over an ultrametric non-unital seminormed ring `K`
(`[NonUnitalSeminormedRing K] [IsUltrametricDist K]`), the triangle inequality
`‖∑ j, a j‖ ≤ sup_j ‖a j‖` removes all dimension factors from matrix–vector sup-norm estimates:

* `Matrix.norm_mulVec_le_of_norm_le`: if `0 ≤ c` and `‖M i j‖ ≤ c` for all `i, j`, then
  `‖M.mulVec x‖ ≤ c * ‖x‖` in the sup norm on `m → K` and `l → K`.
* `Matrix.elementwise_norm_mulVec_le_of_isUltrametricDist`: with the elementwise sup norm on
  matrices (`Matrix.Norms.Elementwise`), `‖M.mulVec x‖ ≤ ‖M‖ * ‖x‖`.

## Provenance

`Matrix.norm_mulVec_le_of_norm_le` is adapted from `New.norm_mulVec_le_of_nonneg` in
`grh/src/Lib/General/LinearAlgebra/MatrixNormBounds.lean`
(https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/General/LinearAlgebra/MatrixNormBounds.lean)
of `grh-lean` (Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from `[NormedField K]` to
`[NonUnitalSeminormedRing K]` and paired with its elementwise sup-norm corollary.
-/

public section

namespace Matrix

variable {K l m : Type*} [NonUnitalSeminormedRing K] [IsUltrametricDist K]

/-- **Ultrametric matrix–vector sup-norm bound.** Over an ultrametric non-unital seminormed ring,
a matrix whose entries have norm at most `c ≥ 0` multiplies the sup norm of a vector by at most
`c`, independently of the matrix dimensions. -/
theorem norm_mulVec_le_of_norm_le [Fintype l] [Fintype m] {M : Matrix l m K} {c : ℝ} (hc : 0 ≤ c)
    (hM : ∀ (i : l) (j : m), ‖M i j‖ ≤ c) (x : m → K) :
    ‖M.mulVec x‖ ≤ c * ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hc (norm_nonneg x))).2 fun i ↦ ?_
  rw [M.mulVec_apply_eq_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hc (norm_nonneg x))
    fun j _ ↦ ?_
  exact (norm_mul_le _ _).trans (mul_le_mul (hM i j) (norm_le_pi_norm x j) (norm_nonneg _) hc)

section Elementwise

open scoped Matrix.Norms.Elementwise

/-- Over an ultrametric non-unital seminormed ring, `‖M.mulVec x‖ ≤ ‖M‖ * ‖x‖` in the elementwise
sup norm. -/
theorem elementwise_norm_mulVec_le_of_isUltrametricDist [Fintype l] [Fintype m]
    (M : Matrix l m K) (x : m → K) :
    ‖M.mulVec x‖ ≤ ‖M‖ * ‖x‖ :=
  norm_mulVec_le_of_norm_le (norm_nonneg M) (fun _ _ ↦ norm_apply_le_norm M) x

end Elementwise

end Matrix
