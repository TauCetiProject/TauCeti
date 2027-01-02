/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Topology.MetricSpace.Ultra.Pi

/-!
# Sup-norm bounds for matrix products over ultrametric rings

Over an ultrametric non-unital seminormed ring `K`
(`[NonUnitalSeminormedRing K] [IsUltrametricDist K]`), the triangle inequality
`‖∑ j, a j‖ ≤ sup_j ‖a j‖` removes all dimension factors from the sup-norm estimates of matrix
products:

* `Matrix.norm_mulVec_le_of_norm_le`: if `0 ≤ c` and `‖M i j‖ ≤ c` for all `i, j`, then
  `‖M.mulVec x‖ ≤ c * ‖x‖` in the sup norm on `m → K` and `l → K`.
* `Matrix.iSup_norm_mulVec_le`: if `‖M i j‖ ≤ 1` for all `i, j`, then
  `⨆ i, ‖M.mulVec x i‖ ≤ ⨆ j, ‖x j‖`.
* `Matrix.norm_map_int_mulVec_prod_le`: an integer matrix applied to a pointwise product of two
  vectors over an ultrametric seminormed ring with `‖1‖ = 1` has sup norm at most the product of
  their sup norms.
* `Matrix.elementwise_norm_mulVec_le_of_isUltrametricDist`: with the elementwise sup norm on
  matrices (`Matrix.Norms.Elementwise`), `‖M.mulVec x‖ ≤ ‖M‖ * ‖x‖`.
* `Matrix.instIsUltrametricDist`: the elementwise sup norm is again ultrametric.
* `Matrix.elementwise_norm_mul_le_of_isUltrametricDist`: in the same norm, `‖M * N‖ ≤ ‖M‖ * ‖N‖`.
* `Matrix.elementwiseSeminormedRing`, `Matrix.elementwiseNormedRing`: square matrices over an
  ultrametric seminormed or normed ring are a seminormed or normed ring for the elementwise sup
  norm.

## Provenance

`Matrix.norm_mulVec_le_of_norm_le` is adapted from `New.norm_mulVec_le_of_nonneg` in
`grh/src/Lib/General/LinearAlgebra/MatrixNormBounds.lean`
(https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/General/LinearAlgebra/MatrixNormBounds.lean)
of `grh-lean` (Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from `[NormedField K]` to
`[NonUnitalSeminormedRing K]` and paired with its elementwise sup-norm corollary.
-/

public section

namespace Matrix

variable {K l m n : Type*} [NonUnitalSeminormedRing K] [IsUltrametricDist K]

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

/-- Applying an integer matrix to a pointwise product of two vectors in an ultrametric seminormed
ring with `‖1‖ = 1` does not exceed the product of their sup norms. -/
theorem norm_map_int_mulVec_prod_le {α β γ R : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [SeminormedRing R] [NormOneClass R] [IsUltrametricDist R]
    (L : Matrix α (β × γ) ℤ) (u : β → R) (v : γ → R) :
    ‖L.map (Int.castRingHom R) *ᵥ fun p : β × γ ↦ u p.1 * v p.2‖ ≤ ‖u‖ * ‖v‖ := by
  have h1 : ‖L.map (Int.castRingHom R) *ᵥ fun p : β × γ ↦ u p.1 * v p.2‖ ≤
      ‖fun p : β × γ ↦ u p.1 * v p.2‖ := by
    simpa only [one_mul] using norm_mulVec_le_of_norm_le zero_le_one
      (fun T p' ↦ by
        rw [Matrix.map_apply, Int.coe_castRingHom]
        exact IsUltrametricDist.norm_intCast_le_one R (L T p')) _
  refine h1.trans ?_
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  intro p'
  exact (norm_mul_le _ _).trans (mul_le_mul (norm_le_pi_norm _ p'.1) (norm_le_pi_norm _ p'.2)
    (norm_nonneg _) (norm_nonneg _))

section Elementwise

open scoped Matrix.Norms.Elementwise

/-- Over an ultrametric non-unital seminormed ring, `‖M.mulVec x‖ ≤ ‖M‖ * ‖x‖` in the elementwise
sup norm. -/
theorem elementwise_norm_mulVec_le_of_isUltrametricDist [Fintype l] [Fintype m]
    (M : Matrix l m K) (x : m → K) :
    ‖M.mulVec x‖ ≤ ‖M‖ * ‖x‖ :=
  norm_mulVec_le_of_norm_le (norm_nonneg M) (fun _ _ ↦ norm_apply_le_norm M) x

/-- The elementwise sup norm on matrices over an ultrametric seminormed group is ultrametric. -/
instance instIsUltrametricDist {R : Type*} [SeminormedAddCommGroup R] [IsUltrametricDist R]
    [Fintype l] [Fintype m] : IsUltrametricDist (Matrix l m R) :=
  inferInstanceAs (IsUltrametricDist (l → m → R))

/-- Over an ultrametric non-unital seminormed ring, the elementwise sup norm of matrices is
submultiplicative. -/
theorem elementwise_norm_mul_le_of_isUltrametricDist [Fintype l] [Fintype m] [Fintype n]
    (M : Matrix l m K) (N : Matrix m n K) : ‖M * N‖ ≤ ‖M‖ * ‖N‖ := by
  have h (i : l) (j : n) : ‖(M * N) i j‖ ≤ ‖M‖ * ‖N‖ := by
    rw [Matrix.mul_apply]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ ↦
      norm_mul_le_of_le (norm_apply_le_norm M) (norm_apply_le_norm N)
  exact (norm_le_iff (by positivity)).2 h

-- Reducible, as for the other norms on matrices in Mathlib: a proof installs it as a local
-- instance, and its norm must agree with `Matrix.seminormedAddCommGroup` by instance unfolding.
/-- Square matrices over an ultrametric seminormed ring are a seminormed ring for the elementwise
sup norm. Not declared as an instance because there are several natural choices for defining the
norm of a matrix. -/
abbrev elementwiseSeminormedRing {R : Type*} [SeminormedRing R] [IsUltrametricDist R] [Fintype n]
    [DecidableEq n] : SeminormedRing (Matrix n n R) :=
  { Matrix.seminormedAddCommGroup, (inferInstance : Ring (Matrix n n R)) with
    norm_mul_le := elementwise_norm_mul_le_of_isUltrametricDist }

-- Reducible for the same reason, here for the norm of `Matrix.normedAddCommGroup`.
/-- Square matrices over an ultrametric normed ring are a normed ring for the elementwise sup norm.
Not declared as an instance because there are several natural choices for defining the norm of a
matrix. -/
abbrev elementwiseNormedRing {R : Type*} [NormedRing R] [IsUltrametricDist R] [Fintype n]
    [DecidableEq n] : NormedRing (Matrix n n R) :=
  { Matrix.normedAddCommGroup, elementwiseSeminormedRing with }

end Elementwise

end Matrix
