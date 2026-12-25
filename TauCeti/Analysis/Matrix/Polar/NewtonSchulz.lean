/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Polar.NewtonSchulz
public import TauCeti.Analysis.Matrix.Polar.Rectangular
public import TauCeti.LinearAlgebra.Matrix.NewtonSchulz
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Odd polynomial iterations of Newton–Schulz type on matrices

For real coefficients `c₀, …, cₖ₋₁`, the **odd polynomial step** on a rectangular real or complex
matrix `X` is

`Matrix.oddStep c X = ∑ⱼ cⱼ X (Xᴴ X)ʲ = ∑ⱼ cⱼ (X Xᴴ)ʲ X`.

With three coefficients `(a, b, c)` it is `a X + b (X Xᴴ) X + c (X Xᴴ)² X`, the form in which the
Muon optimizer evaluates its quintic step. The cubic and quintic Newton–Schulz iterations for the
polar factor and Muon's step are the coefficients `TauCeti.cubicCoeffs`,
`TauCeti.quinticCoeffs` and `TauCeti.muonCoeffs`.

The matrix step is the odd polynomial step `TauCeti.oddStep` of the Euclidean linear map
`Matrix.toEuclideanLin X` (`Matrix.toEuclideanLin_oddStep`), so the spectral form of the
iteration transfers to matrices. Write `U` for the canonical polar factor `Matrix.polarFactor X`
and `p = TauCeti.oddScalar c` for the scalar polynomial `t ↦ ∑ⱼ cⱼ t^(2j+1)`. Then

`(oddStep c)^[i] X = U p^[i](√(Xᴴ X))`,

where the function `t ↦ p^[i](√t)` of the Gram matrix `Xᴴ X` is taken with Mathlib's continuous
functional calculus of Hermitian matrices. The Gram matrix of the `i`-th iterate is
`(p^[i](√t))²` of `Xᴴ X`, so its singular values are the values `|p^[i](σⱼ)|` at the singular
values `σⱼ` of `X`; and when `p^[i]` is positive at every nonzero singular value of `X`, the
iterate has the same polar factor as `X`. Thus convergence of the matrix iteration to the polar
factor is a question about the scalar orbits of the singular values, which
`TauCeti.Analysis.SpecialFunctions.NewtonSchulz` studies.

## Main definitions

* `Matrix.oddStep c X`: the odd polynomial step `∑ⱼ cⱼ X (Xᴴ X)ʲ` on matrices.

## Main statements

* `Matrix.toEuclideanLin_oddStep`, `Matrix.toEuclideanLin_oddStep_iterate`: the matrix step and
  its iterates are the odd polynomial step and iterates of the Euclidean linear map.
* `Matrix.oddStep_eq_sum_pow_mul`: `oddStep c X = ∑ⱼ cⱼ (X Xᴴ)ʲ X`.
* `Matrix.oddStep_fin_three`: the three-term form `a X + b (X Xᴴ) X + c (X Xᴴ)² X`.
* `Matrix.oddStep_cubicCoeffs`: over `ℝ`, the cubic step is the rectangular Newton–Schulz step
  `Matrix.newtonSchulz`.
* `Matrix.oddStep_iterate_eq_polarFactor_mul_cfc`: the spectral form `U p^[i](√(Xᴴ X))` of the
  iterates.
* `Matrix.conjTranspose_oddStep_iterate_mul_self`: the Gram matrix `(p^[i](√t))²` of `Xᴴ X` of
  the iterates.
* `Matrix.polarFactor_oddStep_iterate`: the iterates keep the polar factor when `p^[i]` is
  positive at the nonzero singular values.
* `Matrix.polarFactor_newtonSchulz_iterate`, `Matrix.newtonSchulz_iterate_mulVec_injective_iff`:
  below operator norm `√3`, the Newton–Schulz iterates keep the polar factor and the column rank.
* `Matrix.not_newtonSchulz_iterate_mulVec_injective_of_singularValues_eq_sqrt_three`: the bound
  `√3` is sharp, because a singular value `√3` makes every Newton–Schulz iterate after at least
  one step lose column rank.
* `Matrix.opNorm_newtonSchulz_iterate_le_one`: at operator norm at most `2`, every Newton–Schulz
  iterate after at least one step has operator norm at most `1`.

## References

* J. Bernstein and L. Newhouse, *Old optimizer, new norm: an anthology*, 2024,
  arXiv:2409.20325, Appendix A, for the spectral form of the cubic iteration on invertible
  matrices.
* K. Jordan et al., *Muon: an optimizer for hidden layers in neural networks*, 2024,
  <https://kellerjordan.github.io/posts/muon/>, section *Proving that NS iteration
  orthogonalizes the update*, for the form `a X + b (X Xᴴ) X + c (X Xᴴ)² X` of the step.
* A prior formalization of the spectral form for invertible square real matrices, in singular
  value decomposition coordinates, is in lean4-mlir (https://github.com/brettkoonce/lean4-mlir,
  `LeanMlir/Proofs/Foundation/Muon/SpectralForm.lean`, BSD-3 licensed).
-/

public section

noncomputable section

namespace Matrix

open TauCeti (oddScalar)

variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- The **odd polynomial step** `X ↦ ∑ⱼ cⱼ X (Xᴴ X)ʲ` on matrices, with real coefficients
`c₀, …, cₖ₋₁`. It is the odd polynomial step `TauCeti.oddStep` of the Euclidean linear map of
`X` (`Matrix.toEuclideanLin_oddStep`). -/
def oddStep {k : ℕ} (c : Fin k → ℝ) (X : Matrix m n 𝕜) : Matrix m n 𝕜 :=
  ∑ j, (c j : 𝕜) • (X * (Xᴴ * X) ^ (j : ℕ))

/-- The defining formula of `Matrix.oddStep`. -/
theorem oddStep_def {k : ℕ} (c : Fin k → ℝ) (X : Matrix m n 𝕜) :
    oddStep c X = ∑ j, (c j : 𝕜) • (X * (Xᴴ * X) ^ (j : ℕ)) :=
  (rfl)

/-- The matrix odd polynomial step is the odd polynomial step of the Euclidean linear map. -/
@[simp]
theorem toEuclideanLin_oddStep {k : ℕ} (c : Fin k → ℝ) (X : Matrix m n 𝕜) :
    toEuclideanLin (oddStep c X) = TauCeti.oddStep c (toEuclideanLin X) := by
  simp only [oddStep_def, TauCeti.oddStep_def, map_sum, map_smul, toLpLin_mul_same, toLpLin_pow,
    toEuclideanLin_conjTranspose_mul]

/-- The iterates of the matrix odd polynomial step are the iterates of the odd polynomial step
of the Euclidean linear map. -/
theorem toEuclideanLin_oddStep_iterate {k : ℕ} (c : Fin k → ℝ) (i : ℕ) (X : Matrix m n 𝕜) :
    toEuclideanLin ((oddStep c)^[i] X) = (TauCeti.oddStep c)^[i] (toEuclideanLin X) :=
  Function.Semiconj.iterate_right (fun Y ↦ toEuclideanLin_oddStep c Y) i X

/-- The odd polynomial step fixes the zero matrix. -/
@[simp]
theorem oddStep_zero {k : ℕ} (c : Fin k → ℝ) : oddStep c (0 : Matrix m n 𝕜) = 0 :=
  toEuclideanLin.injective <| by simp

/-- The odd polynomial step is an odd function of the matrix. -/
@[simp]
theorem oddStep_neg {k : ℕ} (c : Fin k → ℝ) (X : Matrix m n 𝕜) :
    oddStep c (-X) = -oddStep c X :=
  toEuclideanLin.injective <| by simp

/-- The odd polynomial step in the form `∑ⱼ cⱼ (X Xᴴ)ʲ X`, with the powers of the row Gram
matrix `X Xᴴ` on the left. -/
theorem oddStep_eq_sum_pow_mul [DecidableEq m] {k : ℕ} (c : Fin k → ℝ) (X : Matrix m n 𝕜) :
    oddStep c X = ∑ j, (c j : 𝕜) • ((X * Xᴴ) ^ (j : ℕ) * X) :=
  toEuclideanLin.injective <| by
    simp only [toEuclideanLin_oddStep, TauCeti.oddStep_eq_sum_pow_comp, map_sum, map_smul,
      toLpLin_mul_same, toLpLin_pow, toEuclideanLin_conjTranspose_eq_adjoint]

/-- The three-term form `a X + b (X Xᴴ) X + c (X Xᴴ)² X` of an odd polynomial step with three
coefficients, such as the quintic Newton–Schulz step and Muon's step. -/
theorem oddStep_fin_three (c : Fin 3 → ℝ) (X : Matrix m n 𝕜) :
    oddStep c X = (c 0 : 𝕜) • X + (c 1 : 𝕜) • (X * Xᴴ * X) +
      (c 2 : 𝕜) • (X * Xᴴ * (X * Xᴴ) * X) := by
  classical
  simp [oddStep_eq_sum_pow_mul, Fin.sum_univ_three, pow_two, add_assoc]

/-- Over `ℝ`, the odd polynomial step with the cubic coefficients `(3/2, -1/2)` is the
rectangular Newton–Schulz step `A ↦ ½ A (3 - Aᵀ A)`. -/
theorem oddStep_cubicCoeffs :
    oddStep (m := m) (n := n) (𝕜 := ℝ) TauCeti.cubicCoeffs = newtonSchulz := by
  ext1 A
  rw [oddStep_def, newtonSchulz_eq_add_half_defect, Fin.sum_univ_two, TauCeti.cubicCoeffs_def,
    conjTranspose_eq_transpose_of_trivial, invOf_eq_inv, Matrix.mul_sub, Matrix.mul_one]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, Matrix.mul_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, RCLike.ofReal_real_eq_id, id_eq]
  module

/-! ### The spectral form -/

/-- **Spectral form of the odd polynomial iteration on matrices:**
`(oddStep c)^[i] X = U p^[i](√(Xᴴ X))`, where `U` is the canonical polar factor of `X`,
`p = oddScalar c`, and the function `t ↦ p^[i](√t)` of the Gram matrix `Xᴴ X` is taken with the
continuous functional calculus. -/
theorem oddStep_iterate_eq_polarFactor_mul_cfc {k : ℕ} (c : Fin k → ℝ) (i : ℕ)
    (X : Matrix m n 𝕜) :
    (oddStep c)^[i] X = X.polarFactor * cfc (fun t ↦ (oddScalar c)^[i] √t) (Xᴴ * X) := by
  apply toEuclideanLin.injective
  rw [toEuclideanLin_oddStep_iterate, TauCeti.oddStep_iterate_eq_polarFactor_comp_cfc,
    toLpLin_mul_same, toEuclideanLin_polarFactor,
    toEuclideanLin_cfc_comp_sqrt_conjTranspose_mul_self]

/-- **The Gram matrix of the odd polynomial iterates.** The Gram matrix of the `i`-th iterate is
the function `t ↦ (p^[i](√t))²` of the Gram matrix `Xᴴ X`, for `p = oddScalar c`. So the
singular values of the iterate are the values `|p^[i](σⱼ)|` at the singular values `σⱼ`
of `X`. -/
theorem conjTranspose_oddStep_iterate_mul_self {k : ℕ} (c : Fin k → ℝ) (i : ℕ)
    (X : Matrix m n 𝕜) :
    ((oddStep c)^[i] X)ᴴ * (oddStep c)^[i] X =
      cfc (fun t ↦ ((oddScalar c)^[i] √t) ^ 2) (Xᴴ * X) := by
  apply toEuclideanLin.injective
  rw [toEuclideanLin_conjTranspose_mul, toEuclideanLin_oddStep_iterate,
    TauCeti.oddStep_iterate_eq_polarFactor_comp_cfc,
    LinearMap.adjoint_comp_self_polarFactor_comp_cfc _
      (Function.iterate_fixed (TauCeti.oddScalar_zero c) i),
    ← toEuclideanLin_cfc_comp_sqrt_conjTranspose_mul_self]
  simp only [Pi.pow_apply]

/-- If the scalar iterate `p^[i]` is positive at every nonzero singular value of `X`, for
`p = oddScalar c`, then the `i`-th odd polynomial iterate of `X` has the same polar factor
as `X`. -/
theorem polarFactor_oddStep_iterate {k : ℕ} (c : Fin k → ℝ) (i : ℕ) (X : Matrix m n 𝕜)
    (h : ∀ j, (toEuclideanLin X).singularValues j ≠ 0 →
      0 < (oddScalar c)^[i] ((toEuclideanLin X).singularValues j)) :
    ((oddStep c)^[i] X).polarFactor = X.polarFactor :=
  toEuclideanLin.injective <| by
    rw [toEuclideanLin_polarFactor, toEuclideanLin_oddStep_iterate,
      TauCeti.polarFactor_oddStep_iterate c i _ h, toEuclideanLin_polarFactor]

/-! ### The cubic Newton–Schulz iteration below `√3` -/

/-- If the operator norm of a real matrix `A` is less than `√3`, then every Newton–Schulz
iterate of `A` has the same polar factor as `A`. -/
theorem polarFactor_newtonSchulz_iterate {A : Matrix m n ℝ}
    (hA : ‖(toEuclideanLin A).toContinuousLinearMap‖ < √3) (k : ℕ) :
    (newtonSchulz^[k] A).polarFactor = A.polarFactor := by
  rw [← TauCeti.UnitarilyInvariantSeminorm.opNorm_apply] at hA
  apply toEuclideanLin.injective
  rw [toEuclideanLin_polarFactor, toEuclideanLin_polarFactor, ← oddStep_cubicCoeffs,
    toEuclideanLin_oddStep_iterate]
  exact (toEuclideanLin A).polarFactor_oddStep_cubicCoeffs_iterate
    (fun i ↦ ((toEuclideanLin A).singularValues_le_opNorm i).trans_lt hA) k

/-- If the operator norm of a real matrix `A` is less than `√3`, then every Newton–Schulz
iterate of `A` has full column rank exactly when `A` has. -/
theorem newtonSchulz_iterate_mulVec_injective_iff {A : Matrix m n ℝ}
    (hA : ‖(toEuclideanLin A).toContinuousLinearMap‖ < √3) (k : ℕ) :
    Function.Injective (newtonSchulz^[k] A).mulVec ↔ Function.Injective A.mulVec := by
  rw [← TauCeti.UnitarilyInvariantSeminorm.opNorm_apply] at hA
  rw [← injective_toEuclideanLin_iff, ← injective_toEuclideanLin_iff, ← LinearMap.ker_eq_bot,
    ← LinearMap.ker_eq_bot, ← oddStep_cubicCoeffs, toEuclideanLin_oddStep_iterate,
    (toEuclideanLin A).ker_oddStep_cubicCoeffs_iterate
      (fun i ↦ ((toEuclideanLin A).singularValues_le_opNorm i).trans_lt hA) k]

/-- If a real matrix `A` has the singular value `√3`, for instance if its operator norm is `√3`,
then no Newton–Schulz iterate of `A` after at least one step has full column rank. So the bound
`√3` of `Matrix.newtonSchulz_iterate_mulVec_injective_iff` is sharp. -/
theorem not_newtonSchulz_iterate_mulVec_injective_of_singularValues_eq_sqrt_three
    {A : Matrix m n ℝ} {i : ℕ} (hi : (toEuclideanLin A).singularValues i = √3) {k : ℕ}
    (hk : k ≠ 0) :
    ¬ Function.Injective (newtonSchulz^[k] A).mulVec := by
  rw [← injective_toEuclideanLin_iff, ← oddStep_cubicCoeffs, toEuclideanLin_oddStep_iterate]
  exact (toEuclideanLin A).not_injective_oddStep_cubicCoeffs_iterate_of_singularValues_eq_sqrt_three
    hi hk

/-- If the operator norm of a real matrix `A` is at most `2`, then every Newton–Schulz iterate
of `A` after at least one step has operator norm at most `1`. -/
theorem opNorm_newtonSchulz_iterate_le_one {A : Matrix m n ℝ}
    (hA : ‖(toEuclideanLin A).toContinuousLinearMap‖ ≤ 2) {k : ℕ} (hk : k ≠ 0) :
    ‖(toEuclideanLin (newtonSchulz^[k] A)).toContinuousLinearMap‖ ≤ 1 := by
  rw [← TauCeti.UnitarilyInvariantSeminorm.opNorm_apply] at hA ⊢
  rw [← oddStep_cubicCoeffs, toEuclideanLin_oddStep_iterate]
  exact (toEuclideanLin A).opNorm_oddStep_cubicCoeffs_iterate_le_one
    (fun i ↦ ((toEuclideanLin A).singularValues_le_opNorm i).trans hA) hk

end Matrix
