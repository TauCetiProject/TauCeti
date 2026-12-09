/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed

/-!
# Operator norms of matrices as Lipschitz constants

The affine map `x ↦ A *ᵥ x + b` of a matrix `A` is Lipschitz with constant the operator norm of
`A`, and no smaller constant works. Two operator norms are considered:

* the `ℓ²` operator norm (scoped `Matrix.Norms.L2Operator`), for the map between Euclidean spaces:
  `Matrix.lipschitzWith_toLp_mulVec_add` and `Matrix.lipschitzWith_toLp_mulVec_add_iff`;
* the `ℓ∞` operator norm `max_i ∑_j ‖A i j‖` (scoped `Matrix.Norms.Operator`), for the map between
  function types with their sup norms: `Matrix.lipschitzWith_mulVec_add` and
  `Matrix.lipschitzWith_mulVec_add_iff`.

The translation `b` does not affect the constant. These bound the Lipschitz constant of each affine
layer of a neural network.
-/

public section

open scoped NNReal Matrix

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n]

section L2

open scoped Matrix.Norms.L2Operator

variable {𝕜 : Type*} [RCLike 𝕜] [DecidableEq n]

/-- The affine map `x ↦ A *ᵥ x + b` between Euclidean spaces is Lipschitz with constant the
`ℓ²` operator norm of `A`. -/
theorem lipschitzWith_toLp_mulVec_add (A : Matrix m n 𝕜) (b : m → 𝕜) :
    LipschitzWith ‖A‖₊ fun x : EuclideanSpace 𝕜 n ↦ WithLp.toLp 2 (A *ᵥ WithLp.ofLp x + b) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← WithLp.toLp_sub, add_sub_add_right_eq_sub, ← mulVec_sub,
      ← WithLp.ofLp_sub]
    exact A.l2_opNorm_mulVec (x - y)

/-- The `ℓ²` operator norm of `A` is the least Lipschitz constant of the affine map
`x ↦ A *ᵥ x + b` between Euclidean spaces. -/
theorem lipschitzWith_toLp_mulVec_add_iff {A : Matrix m n 𝕜} {b : m → 𝕜} {K : ℝ≥0} :
    LipschitzWith K (fun x : EuclideanSpace 𝕜 n ↦ WithLp.toLp 2 (A *ᵥ WithLp.ofLp x + b)) ↔
      ‖A‖₊ ≤ K := by
  refine ⟨fun h ↦ ?_, fun h ↦ (lipschitzWith_toLp_mulVec_add A b).weaken h⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ K.coe_nonneg fun x ↦ ?_
  simpa [dist_eq_norm, ← WithLp.toLp_sub, toLpLin_apply] using h.dist_le_mul x 0

end L2

section Linfty

open scoped Matrix.Norms.Operator

/-- The affine map `x ↦ A *ᵥ x + b` of function types with their sup norms is Lipschitz with
constant the `ℓ∞` operator norm `max_i ∑_j ‖A i j‖` of `A`. -/
theorem lipschitzWith_mulVec_add {α : Type*} [SeminormedRing α] (A : Matrix m n α)
    (b : m → α) : LipschitzWith ‖A‖₊ fun x : n → α ↦ A *ᵥ x + b :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub, ← mulVec_sub]
    exact linfty_opNorm_mulVec A (x - y)

/-- The `ℓ∞` operator norm `max_i ∑_j ‖A i j‖` of `A` is the least Lipschitz constant of the
affine map `x ↦ A *ᵥ x + b` of function types with their sup norms. -/
theorem lipschitzWith_mulVec_add_iff {α : Type*} [NontriviallyNormedField α]
    [NormedAlgebra ℝ α] {A : Matrix m n α} {b : m → α} {K : ℝ≥0} :
    LipschitzWith K (fun x : n → α ↦ A *ᵥ x + b) ↔ ‖A‖₊ ≤ K := by
  refine ⟨fun h ↦ ?_, fun h ↦ (lipschitzWith_mulVec_add A b).weaken h⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, linfty_opNorm_eq_opNorm]
  refine ContinuousLinearMap.opNorm_le_bound _ K.coe_nonneg fun x ↦ ?_
  simpa [dist_eq_norm] using h.dist_le_mul x 0

end Linfty

end Matrix
