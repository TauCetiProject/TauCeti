/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Group.Ultra

import Mathlib.Data.Matrix.Mul

/-!
# Sup-norm bounds for matrix–vector and matrix–matrix products over ultrametric rings

Over an ultrametric non-unital seminormed ring `K`
(`[NonUnitalSeminormedRing K] [IsUltrametricDist K]`), the triangle inequality
`‖∑ j, a j‖ ≤ sup_j ‖a j‖` removes all dimension factors from matrix–vector and matrix–matrix
sup-norm estimates:

* `Matrix.norm_mulVec_le_of_nonneg`: if `0 ≤ c` and `‖M i j‖ ≤ c` for all `i, j`, then
  `‖M.mulVec x‖ ≤ c * ‖x‖` in the sup norm on `m → K` and `l → K`.
* `Matrix.norm_mulVec_le`: with the elementwise sup norm on matrices (`Matrix.Norms.Elementwise`),
  `‖M.mulVec x‖ ≤ ‖M‖ * ‖x‖`.
* `Matrix.norm_mul_apply_le_of_nonneg`: if `0 ≤ c₁`, `0 ≤ c₂`, `‖A i j‖ ≤ c₁`, and `‖B j k‖ ≤ c₂`,
  then `‖(A * B) i k‖ ≤ c₁ * c₂`.
* `Matrix.norm_mul_le`: the elementwise sup norm on matrices over an ultrametric non-unital
  seminormed ring is submultiplicative: `‖A * B‖ ≤ ‖A‖ * ‖B‖`.
* `Matrix.norm_pow_le`: over an ultrametric seminormed ring (`[SeminormedRing K]`), for `1 ≤ k`,
  `‖A ^ k‖ ≤ ‖A‖ ^ k` in the elementwise sup norm.

## Provenance

`Matrix.norm_mulVec_le_of_nonneg` is adapted from `New.norm_mulVec_le_of_nonneg` in
`grh/src/Lib/General/LinearAlgebra/MatrixNormBounds.lean`
(https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/General/LinearAlgebra/MatrixNormBounds.lean)
of `grh-lean` (Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from `[NormedField K]` to
`[NonUnitalSeminormedRing K]` and paired with the corresponding elementwise-norm multiplication and
power bounds.
-/

public section

namespace Matrix

section NonUnital

variable {K l m n : Type*} [NonUnitalSeminormedRing K] [IsUltrametricDist K]

/-- **Ultrametric matrix–vector sup-norm bound.** Over an ultrametric non-unital seminormed ring,
a matrix whose entries have norm at most `c ≥ 0` multiplies the sup norm of a vector by at most
`c`, independently of the matrix dimensions. -/
theorem norm_mulVec_le_of_nonneg [Fintype l] [Fintype m] {M : Matrix l m K} {c : ℝ} (hc : 0 ≤ c)
    (hM : ∀ (i : l) (j : m), ‖M i j‖ ≤ c) (x : m → K) :
    ‖M.mulVec x‖ ≤ c * ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hc (norm_nonneg x))).2 fun i ↦ ?_
  rw [M.mulVec_apply_eq_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hc (norm_nonneg x))
    fun j _ ↦ ?_
  exact (norm_mul_le _ _).trans (mul_le_mul (hM i j) (norm_le_pi_norm x j) (norm_nonneg _) hc)

/-- **Ultrametric entrywise product bound.** Over an ultrametric non-unital seminormed ring, if
every entry of `A` has norm at most `c₁ ≥ 0` and every entry of `B` has norm at most `c₂ ≥ 0`,
then every entry of `A * B` has norm at most `c₁ * c₂`. -/
theorem norm_mul_apply_le_of_nonneg [Fintype m] {A : Matrix l m K} {B : Matrix m n K}
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hA : ∀ i j, ‖A i j‖ ≤ c₁) (hB : ∀ j k, ‖B j k‖ ≤ c₂) (i : l) (k : n) :
    ‖(A * B) i k‖ ≤ c₁ * c₂ := by
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hc₁ hc₂) fun j _ ↦ ?_
  exact (norm_mul_le _ _).trans (mul_le_mul (hA i j) (hB j k) (norm_nonneg _) hc₁)

section Elementwise

open scoped Matrix.Norms.Elementwise

/-- Over an ultrametric non-unital seminormed ring, `‖M.mulVec x‖ ≤ ‖M‖ * ‖x‖` in the elementwise
sup norm. -/
theorem norm_mulVec_le [Fintype l] [Fintype m] (M : Matrix l m K) (x : m → K) :
    ‖M.mulVec x‖ ≤ ‖M‖ * ‖x‖ :=
  norm_mulVec_le_of_nonneg (norm_nonneg M) (fun _ _ ↦ norm_apply_le_norm M) x

/-- Over an ultrametric non-unital seminormed ring, the elementwise sup norm on matrices is
submultiplicative: `‖A * B‖ ≤ ‖A‖ * ‖B‖`. -/
theorem norm_mul_le [Fintype l] [Fintype m] [Fintype n] (A : Matrix l m K) (B : Matrix m n K) :
    ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  refine (norm_le_iff (mul_nonneg (norm_nonneg A) (norm_nonneg B))).2 fun i k ↦ ?_
  exact norm_mul_apply_le_of_nonneg (norm_nonneg A) (norm_nonneg B)
    (fun _ _ ↦ norm_apply_le_norm A) (fun _ _ ↦ norm_apply_le_norm B) i k

end Elementwise

end NonUnital

section Unital

open scoped Matrix.Norms.Elementwise

/-- Over an ultrametric seminormed ring, `‖A ^ k‖ ≤ ‖A‖ ^ k` in the elementwise sup norm for every
positive exponent `k ≥ 1`. -/
theorem norm_pow_le {K n : Type*} [SeminormedRing K] [IsUltrametricDist K]
    [Fintype n] [DecidableEq n] (A : Matrix n n K) {k : ℕ} (hk : 1 ≤ k) :
    ‖A ^ k‖ ≤ ‖A‖ ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, pow_succ, pow_succ]
    exact (Matrix.norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg A))

end Unital

end Matrix
