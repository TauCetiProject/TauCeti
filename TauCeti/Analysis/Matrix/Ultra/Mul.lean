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
* `Matrix.iSup_norm_mulVec_le`: if `‖M i j‖ ≤ 1` for all `i, j`, then
  `⨆ i, ‖M.mulVec x i‖ ≤ ⨆ j, ‖x j‖`.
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

/-- A matrix with entries in the closed unit ball of an ultrametric non-unital seminormed ring does
not increase the largest norm of a coordinate (`Matrix.norm_mulVec_le_of_norm_le` with `c = 1`,
stated with the supremum of the coordinate norms). -/
theorem iSup_norm_mulVec_le [Finite l] [Fintype m] (M : Matrix l m K) (hM : ∀ i j, ‖M i j‖ ≤ 1)
    (x : m → K) :
    ⨆ i, ‖M.mulVec x i‖ ≤ ⨆ j, ‖x j‖ := by
  let _ := Fintype.ofFinite l
  have h0 : 0 ≤ ⨆ j, ‖x j‖ := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have hx : ‖x‖ ≤ ⨆ j, ‖x j‖ :=
    (pi_norm_le_iff_of_nonneg h0).2 fun j ↦
      le_ciSup (f := fun j ↦ ‖x j‖) (Finite.bddAbove_range _) j
  refine Real.iSup_le (fun i ↦ (norm_le_pi_norm (M.mulVec x) i).trans ?_) h0
  exact (norm_mulVec_le_of_norm_le zero_le_one hM x).trans ((one_mul _).trans_le hx)

section Elementwise

open scoped Matrix.Norms.Elementwise

/-- Over an ultrametric non-unital seminormed ring, `‖M.mulVec x‖ ≤ ‖M‖ * ‖x‖` in the elementwise
sup norm. -/
theorem elementwise_norm_mulVec_le_of_isUltrametricDist [Fintype l] [Fintype m]
    (M : Matrix l m K) (x : m → K) :
    ‖M.mulVec x‖ ≤ ‖M‖ * ‖x‖ :=
  norm_mulVec_le_of_norm_le (norm_nonneg M) (fun _ _ ↦ norm_apply_le_norm M) x

/-- The elementwise sup norm is submultiplicative for rectangular matrices over
an ultrametric non-unital seminormed ring. -/
theorem elementwise_norm_mul_le_of_isUltrametricDist {k : Type*}
    [Fintype l] [Fintype m] [Fintype k] (a : Matrix l m K) (b : Matrix m k K) :
    ‖a * b‖ ≤ ‖a‖ * ‖b‖ := by
  refine (Matrix.norm_le_iff (by positivity)).mpr fun i j ↦ ?_
  let u := fun r ↦ b r j
  have hu : ‖u‖ ≤ ‖b‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ ↦ norm_apply_le_norm b
  exact (norm_le_pi_norm (a.mulVec u) i).trans <|
    (elementwise_norm_mulVec_le_of_isUltrametricDist a u).trans <|
      mul_le_mul_of_nonneg_left hu (norm_nonneg a)

end Elementwise

end Matrix
