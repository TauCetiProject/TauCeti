/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Polar.Shampoo
public import TauCeti.Analysis.Matrix.FunctionalCalculus
public import TauCeti.Analysis.Matrix.Polar.Rectangular
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# The Shampoo identity for matrices

Let `A` be a rectangular real or complex matrix with canonical polar factor
`U = Matrix.polarFactor A`. Write `φ(t) = t^(-1/4)` (`TauCeti.shampooWeight`) and
`ψ(t) = t^(-1/2) = (√t)⁻¹` for `t > 0`, both extended by `0` to `t ≤ 0`. With Mathlib's
functional calculus `cfc` of the Hermitian Gram matrices `A Aᴴ` and `Aᴴ A`,

`φ(A Aᴴ) A φ(Aᴴ A) = U`, `ψ(A Aᴴ) A = U`, `A ψ(Aᴴ A) = U`.

The first identity says that a Shampoo step on a single gradient matrix, with accumulation and
damping switched off, is the polar factor of that gradient: the preconditioners `L = A Aᴴ` and
`R = Aᴴ A` enter as `L^(-1/4) A R^(-1/4)`. No rank assumption is made. Since the weights vanish
at `0`, the right weight annihilates the kernel of `A` and the left weight annihilates the
orthogonal complement of its column space, exactly as `U` does; for a matrix of full column rank
the result is the factor `U` with orthonormal columns.

All three are instances of `Matrix.cfc_mul_mul_cfc_eq_polarFactor`: if `f t g t = (√t)⁻¹` for
every `t > 0`, then `f(A Aᴴ) A g(Aᴴ A) = U`. It is the identity
`LinearMap.cfc_comp_comp_cfc_eq_polarFactor` for the Euclidean linear map `Matrix.toEuclideanLin A`,
read in matrix coordinates through `Matrix.IsHermitian.toEuclideanLin_cfc`, which identifies the
matrix functional calculus with the finite symmetric calculus of the Euclidean operator.

## Main statements

* `Matrix.cfc_mul_mul_cfc_eq_polarFactor`: `f(A Aᴴ) A g(Aᴴ A) = U` whenever
  `f t g t = (√t)⁻¹` for `t > 0`.
* `Matrix.shampoo_eq_polarFactor`: the Shampoo identity `φ(A Aᴴ) A φ(Aᴴ A) = U`.
* `Matrix.cfc_inv_sqrt_mul_eq_polarFactor`, `Matrix.mul_cfc_inv_sqrt_eq_polarFactor`: the
  one-sided forms `ψ(A Aᴴ) A = U` and `A ψ(Aᴴ A) = U`.

## References

* J. Bernstein and L. Newhouse, *Old optimizer, new norm: an anthology*, 2024,
  arXiv:2409.20325, Equations (15)–(16) and Appendix A, Equation (35), for invertible `A`.
* V. Gupta, T. Koren and Y. Singer, *Shampoo: preconditioned stochastic tensor optimization*,
  ICML 2018, arXiv:1802.09568, Algorithm 1, as the origin of the Shampoo optimizer.
* A prior formalization for invertible square real matrices, in singular value decomposition
  coordinates, is in lean4-mlir (https://github.com/brettkoonce/lean4-mlir,
  `LeanMlir/Proofs/Foundation/Muon/Geometry.lean`, BSD-3 licensed).
-/

public section

namespace Matrix

variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **Two-sided preconditioning gives the polar factor.** If `f t g t = (√t)⁻¹` for every
`t > 0`, then `f(A Aᴴ) A g(Aᴴ A) = U` for the canonical polar factor `U` of the matrix `A`, with
no rank assumption on `A`. -/
theorem cfc_mul_mul_cfc_eq_polarFactor (A : Matrix m n 𝕜) {f g : ℝ → ℝ}
    (hfg : ∀ t, 0 < t → f t * g t = (√t)⁻¹) :
    cfc f (A * Aᴴ) * A * cfc g (Aᴴ * A) = A.polarFactor := by
  -- The Euclidean operators of the functions of the Gram matrices are the symmetric calculi of
  -- the Gram operators of `A.toEuclideanLin`, by their action on eigenvectors.
  have hl : toEuclideanLin (cfc f (A * Aᴴ)) =
      (LinearMap.isSymmetric_self_comp_adjoint (toEuclideanLin A)).cfc f :=
    (LinearMap.IsSymmetric.eq_cfc_iff _ f).mpr fun _ _ hx ↦
      (isHermitian_mul_conjTranspose_self A).toEuclideanLin_cfc_apply_of_apply_eq_smul f
        (by rwa [toEuclideanLin_mul_conjTranspose])
  have hr : toEuclideanLin (cfc g (Aᴴ * A)) =
      (LinearMap.isSymmetric_adjoint_comp_self (toEuclideanLin A)).cfc g :=
    (LinearMap.IsSymmetric.eq_cfc_iff _ g).mpr fun _ _ hx ↦
      (isHermitian_conjTranspose_mul_self A).toEuclideanLin_cfc_apply_of_apply_eq_smul g
        (by rwa [toEuclideanLin_conjTranspose_mul])
  apply toEuclideanLin.injective
  rw [toLpLin_mul_same, toLpLin_mul_same, toEuclideanLin_polarFactor, hl, hr,
    LinearMap.comp_assoc]
  exact (toEuclideanLin A).cfc_comp_comp_cfc_eq_polarFactor hfg

/-- **The Shampoo identity for matrices.** Preconditioning a matrix `A` on both sides by the
Shampoo weight `t ↦ t^(-1/4)` of its Gram matrices `A Aᴴ` and `Aᴴ A` (Shampoo without
accumulation or damping) gives its canonical polar factor: `φ(A Aᴴ) A φ(Aᴴ A) = U`, for every
rectangular matrix `A`, of any rank. -/
theorem shampoo_eq_polarFactor (A : Matrix m n 𝕜) :
    cfc TauCeti.shampooWeight (A * Aᴴ) * A * cfc TauCeti.shampooWeight (Aᴴ * A) =
      A.polarFactor :=
  A.cfc_mul_mul_cfc_eq_polarFactor fun t _ ↦ TauCeti.shampooWeight_mul_self t

/-- **Left preconditioning gives the polar factor:** `ψ(A Aᴴ) A = U` for `ψ(t) = (√t)⁻¹`, which
is `t^(-1/2)` for `t > 0` and `0` for `t ≤ 0`. -/
theorem cfc_inv_sqrt_mul_eq_polarFactor (A : Matrix m n 𝕜) :
    cfc (fun t ↦ (√t)⁻¹) (A * Aᴴ) * A = A.polarFactor := by
  rw [← A.cfc_mul_mul_cfc_eq_polarFactor (g := fun _ ↦ 1) fun t _ ↦ mul_one _,
    cfc_const_one ℝ (Aᴴ * A) (isHermitian_conjTranspose_mul_self A).isSelfAdjoint,
    Matrix.mul_one]

omit [DecidableEq m] in
/-- **Right preconditioning gives the polar factor:** `A ψ(Aᴴ A) = U` for `ψ(t) = (√t)⁻¹`, which
is `t^(-1/2)` for `t > 0` and `0` for `t ≤ 0`. -/
theorem mul_cfc_inv_sqrt_eq_polarFactor (A : Matrix m n 𝕜) :
    A * cfc (fun t ↦ (√t)⁻¹) (Aᴴ * A) = A.polarFactor := by
  classical
  rw [← A.cfc_mul_mul_cfc_eq_polarFactor (f := fun _ ↦ 1) fun t _ ↦ one_mul _,
    cfc_const_one ℝ (A * Aᴴ) (isHermitian_mul_conjTranspose_self A).isSelfAdjoint,
    Matrix.one_mul]

/-! ### Example

For `A = [[0, 2], [0, 0]]` the Gram matrices are `A Aᴴ = diag(4, 0)` and `Aᴴ A = diag(0, 4)`, so
the Shampoo preconditioners are `diag(4^(-1/4), 0)` and `diag(0, 4^(-1/4))`. Their product with
`A` is `[[0, 1], [0, 0]]`, which is therefore the polar factor of `A`, although `A` has rank one.
-/

example :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := !![0, 2; 0, 0]
    A * Aᴴ = diagonal (fun i ↦ ((![4, 0] i : ℝ) : 𝕜)) ∧
      Aᴴ * A = diagonal (fun i ↦ ((![0, 4] i : ℝ) : 𝕜)) ∧ A.polarFactor = !![0, 1; 0, 0] := by
  intro A
  have hA : Aᴴ = !![0, 0; 2, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hl : A * Aᴴ = diagonal (fun i ↦ ((![4, 0] i : ℝ) : 𝕜)) := by
    rw [hA]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, mul_apply, Fin.sum_univ_two, RCLike.ofReal_ofNat]
  have hr : Aᴴ * A = diagonal (fun i ↦ ((![0, 4] i : ℝ) : 𝕜)) := by
    rw [hA]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, mul_apply, Fin.sum_univ_two, RCLike.ofReal_ofNat]
  refine ⟨hl, hr, ?_⟩
  have h4 : (TauCeti.shampooWeight 4 : 𝕜) * 2 * TauCeti.shampooWeight 4 = 1 := by
    rw [mul_right_comm, ← RCLike.ofReal_mul, TauCeti.shampooWeight_mul_self,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    push_cast
    norm_num
  rw [← A.shampoo_eq_polarFactor, hl, hr, cfc_diagonal_ofReal, cfc_diagonal_ofReal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A, h4, TauCeti.shampooWeight_of_nonpos le_rfl]

end Matrix
