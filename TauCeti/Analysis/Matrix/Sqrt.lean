/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Sqrt.Basic
import TauCeti.Topology.EMetricSpace.Lipschitz
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Sandwiches by the square root of a positive-semidefinite matrix

The continuous-functional-calculus square root `CFC.sqrt S` of a matrix `S` is positive
semidefinite (`CFC.sqrt_nonneg`), hence Hermitian. Sandwiching a Hermitian matrix `Θ` between
two copies of it gives the Hermitian matrix `CFC.sqrt S * Θ * CFC.sqrt S`, whose quadratic form
is the pullback of the quadratic form of `Θ` along `CFC.sqrt S`. For positive-semidefinite `S`,
its pencils `1 - c • (CFC.sqrt S * Θ * CFC.sqrt S)` have the same determinant as those of
`Θ * S`, by Sylvester's determinant identity and `CFC.sqrt S * CFC.sqrt S = S`; by cyclicity, the
sandwich and its square also have the same traces as `Θ * S` and `Θ * S * Θ * S`.

Over the reals the square root is symmetric, so for a positive-definite `T` the identity
`CFC.sqrt T * CFC.sqrt T = T` exhibits `T` as `C * Cᵀ` with `C` invertible.

The sandwich is the matrix whose eigenvalues govern the exponential moments of a Gaussian
quadratic form, and the determinant identity is what turns its spectral formula into a formula
in the original parameters.

When `S` is positive definite the same pencil has a scale form: for any `X`, the matrix `S⁻¹ - X`
is the congruence of `1 - CFC.sqrt S * X * CFC.sqrt S` by `(CFC.sqrt S)⁻¹`, so the two are positive
definite together. Taking `X` to be a scaled matrix `c • Θ` gives the form that appears in an
exponential weight `exp (-trace ((S⁻¹ - c • Θ) * A) / 2)`, where `S` is a scale matrix and `c • Θ`
the tilt of a trace statistic. Its determinant needs no positivity at all, and is computed over a
commutative ring in `TauCeti/LinearAlgebra/Matrix/InvSub.lean`.

## Main results

* `Matrix.isHermitian_sqrt_mul_mul_sqrt` and `Matrix.PosSemidef.sqrt_mul_mul_sqrt` — the
  sandwich of a Hermitian (positive-semidefinite) matrix by a square root is Hermitian (positive
  semidefinite);
* `Matrix.PosSemidef.rank_sqrt` — the square root of a positive-semidefinite matrix has the same
  rank;
* `Matrix.conjTranspose_sqrt` and `Matrix.PosSemidef.sqrt_mul_conjTranspose_sqrt` — the square root
  is its own conjugate transpose, and their product recovers a positive-semidefinite matrix;
* `Matrix.PosSemidef.sqrt_mul_transpose_sqrt` — over the reals, the square root times its
  transpose recovers the matrix;
* `Matrix.PosSemidef.range_toEuclideanLin_sqrt` — its Euclidean linear map has the same range;
* `Matrix.PosSemidef.toEuclideanLin_sqrt_eq_zero_iff` and
  `Matrix.PosSemidef.ker_toEuclideanLin_sqrt` — the kernel is unchanged as well;
* `Matrix.PosSemidef.sqrt_mul_eq_zero_iff`, `Matrix.PosSemidef.mul_sqrt_eq_zero_iff` and
  `Matrix.PosSemidef.sqrt_mul_mul_sqrt_eq_zero_iff` — the same zero products on either side;
* `Matrix.inner_toEuclideanLin_add_toEuclideanCLM_sqrt` — a real quadratic form after an
  affine change of variable;
* `Matrix.sqrt_diagonal_ofReal` — the square root of a diagonal matrix with nonnegative real
  entries is computed entry by entry, with the real form `Matrix.sqrt_diagonal`;
* `Matrix.inv_sqrt_smul_one` — the inverse square root of a scalar matrix `c • 1` is
  `(√c)⁻¹ • 1`;
* `Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin` — the quadratic form of `Θ` at
  `CFC.sqrt S x` is the quadratic form of the sandwich at `x`;
* `Matrix.norm_sq_toEuclideanCLM_sqrt_single` — the squared length of the `i`th column of
  `CFC.sqrt S` is the diagonal entry `(CFC.sqrt S * CFC.sqrt S) i i`;
* `Matrix.lipschitzWith_add_toEuclideanCLM_sqrt` — `z ↦ m + CFC.sqrt S z` is `√a`-Lipschitz from
  the Euclidean norm to the sup norm, when the diagonal entries of `S` are at most `a`;
* `Matrix.PosSemidef.inv_sqrt_mul_inv_sqrt` — the inverse square root squares to the inverse;
* `Matrix.PosSemidef.norm_sq_toEuclideanLin_inv_sqrt` — the squared length of `(CFC.sqrt S)⁻¹ x`
  is the quadratic form of `S⁻¹` at `x` (in these two results `⁻¹` is Lean's totalized matrix
  inverse, which is `0` on a singular matrix; for singular `S` the square root is singular too,
  and both identities reduce to `0 = 0`);
* `Matrix.isHermitian_inv_sqrt_mul_mul_inv_sqrt` and
  `Matrix.PosSemidef.charpoly_inv_sqrt_mul_mul_inv_sqrt` — the sandwich
  `(CFC.sqrt S)⁻¹ * Θ * (CFC.sqrt S)⁻¹` of a Hermitian `Θ` is Hermitian, and for
  positive-semidefinite `S` it has the characteristic polynomial of `S⁻¹ * Θ`;
* `Matrix.PosSemidef.det_one_sub_smul_sqrt_mul_mul_sqrt_eq_det_one_sub_smul_mul` — for
  positive-semidefinite `S`, the pencil determinants of the sandwich and of `Θ * S` agree;
* `Matrix.PosSemidef.charpoly_sqrt_mul_mul_sqrt` — for positive-semidefinite `S`, the sandwich
  has the characteristic polynomial of `S * Θ`;
* `Matrix.PosSemidef.charpoly_sqrt_mul_mul_sqrt_comm` and
  `Matrix.PosSemidef.det_one_sub_smul_sqrt_mul_mul_sqrt_comm` — for positive-semidefinite `X`
  and `Y`, the sandwiches `X^(1/2) Y X^(1/2)` and `Y^(1/2) X Y^(1/2)` have the same characteristic
  polynomial and the same pencil determinants, so spectral functions of a product of two
  positive-semidefinite matrices, such as the factors `det (1 - X^(1/2) Y X^(1/2))` of matrix
  beta and hypergeometric integrands, do not depend on the order of the factors;
* `Matrix.PosSemidef.trace_sqrt_mul_mul_sqrt`,
  `Matrix.PosSemidef.trace_sqrt_mul_mul_sqrt_mul_self` and
  `Matrix.PosSemidef.det_sqrt_mul_mul_sqrt` — for positive-semidefinite `S`, the traces of the
  sandwich and of its square are those of `Θ * S` and `Θ * S * Θ * S`, and its determinant is
  `det S * det Θ`;
* `Matrix.PosSemidef.trace_inv_sqrt_mul_mul_inv_sqrt` and
  `Matrix.PosSemidef.det_inv_sqrt_mul_mul_inv_sqrt` — the inverse-square-root sandwich has
  trace `tr (M * S⁻¹)` and determinant `det M / det S`;
* `Matrix.PosDef.inv_sqrt_mul_mul_inv_sqrt_eq_one_iff` — the sandwich is the identity exactly
  when the sandwiched matrix is `S`;
* `Matrix.PosDef.isUnit_det_sqrt` — the square root of a positive-definite matrix is invertible;
* `Matrix.PosDef.inv_sqrt_mul_mul_conjTranspose_inv_sqrt` — the inverse square root whitens `S`:
  `(CFC.sqrt S)⁻¹ * S * ((CFC.sqrt S)⁻¹)ᴴ = 1`, with the mirror form
  `Matrix.PosDef.conjTranspose_inv_sqrt_mul_mul_inv_sqrt` and the transpose form
  `Matrix.PosDef.inv_sqrt_mul_mul_transpose_inv_sqrt` over a field with trivial star such as `ℝ`;
* `Matrix.PosDef.posDef_inv_sqrt_mul_mul_inv_sqrt` and
  `Matrix.PosDef.charpoly_inv_inv_sqrt_mul_mul_inv_sqrt` — for positive-definite `S`, the
  sandwich of a positive-definite `Θ` by the inverse square root is positive definite, and the
  inverse of the sandwich has the characteristic polynomial of `Θ⁻¹ * S`;
* `Matrix.PosDef.rank_mul_mul_conjTranspose` — `M * S * Mᴴ` has the rank of `M` when `S` is
  positive definite;
* `Matrix.PosDef.inv_sub_eq_conjugate` and `Matrix.PosDef.posDef_inv_sub_iff` — the scale form
  `S⁻¹ - X` of the pencil and its positive-definiteness;
* `Matrix.PosDef.inv_sub_smul_eq_conjugate` and `Matrix.PosDef.posDef_inv_sub_smul_iff` — the same
  two statements for a scaled perturbation `c • Θ`;
* `Matrix.IsHermitian.l2_opNorm_sqrt_mul_mul_sqrt_le` — the spectral norm of the sandwich of a
  Hermitian `Θ` is at most that of `S * Θ`;
* `Matrix.l2_opNorm_sqrt_mul_sqrt_mul_sq_le` — `‖√Q √S T‖² ≤ ‖Q‖ ‖S (T Tᴴ)‖` in the spectral norm,
  for all matrices `Q`, `S` and `T`;
* `Matrix.PosDef.posSemidef_one_sub_sqrt_mul_inv_mul_sqrt` — for positive-definite `W` with
  `A ≤ W`, the sandwich `A^{1/2} W⁻¹ A^{1/2}` is at most `1`;
* `Matrix.PosDef.exists_generalLinearGroup_mul_transpose_eq` — every positive-definite real
  matrix is `C * Cᵀ` for an invertible `C`.
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace MatrixOrder Matrix.Norms.L2Operator NNReal

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι]

open scoped Classical in
/-- The square root of a matrix is its own conjugate transpose. For a matrix which is not positive
semidefinite the square root is `0`. -/
@[simp]
theorem conjTranspose_sqrt (S : Matrix ι ι 𝕜) : (CFC.sqrt S)ᴴ = CFC.sqrt S := by
  rw [← star_eq_conjTranspose, CFC.star_sqrt]

open scoped Classical in
/-- For a positive-semidefinite matrix, its square root times its conjugate transpose is the
matrix. -/
theorem PosSemidef.sqrt_mul_conjTranspose_sqrt {S : Matrix ι ι 𝕜} (hS : S.PosSemidef) :
    CFC.sqrt S * (CFC.sqrt S)ᴴ = S := by
  rw [conjTranspose_sqrt, CFC.sqrt_mul_sqrt_self S hS.nonneg]

open scoped Classical in
/-- The square root of a positive-semidefinite matrix has the same rank as the matrix. -/
@[simp]
theorem PosSemidef.rank_sqrt {S : Matrix ι ι 𝕜} (hS : S.PosSemidef) :
    (CFC.sqrt S).rank = S.rank := by
  have hfac : (CFC.sqrt S)ᴴ * CFC.sqrt S = S := by
    rw [conjTranspose_sqrt, CFC.sqrt_mul_sqrt_self S hS.nonneg]
  conv_rhs => rw [← hfac]
  rw [Matrix.rank_conjTranspose_mul_self]

open scoped Classical in
/-- For a real positive-semidefinite matrix, its square root times its transpose is the matrix. -/
theorem PosSemidef.sqrt_mul_transpose_sqrt {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    CFC.sqrt S * (CFC.sqrt S)ᵀ = S := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hS.sqrt_mul_conjTranspose_sqrt]

/-- The square root of a diagonal matrix whose entries are nonnegative reals is computed entry by
entry. -/
theorem sqrt_diagonal_ofReal [DecidableEq ι] {d : ι → ℝ} (hd : 0 ≤ d) :
    CFC.sqrt (diagonal fun i ↦ (d i : 𝕜)) = diagonal fun i ↦ ((√(d i) : ℝ) : 𝕜) := by
  refine CFC.sqrt_unique ?_
    (PosSemidef.diagonal fun i ↦ RCLike.ofReal_nonneg.2 (Real.sqrt_nonneg (d i))).nonneg
  rw [diagonal_mul_diagonal]
  congr 1
  ext i
  rw [← RCLike.ofReal_mul, Real.mul_self_sqrt (hd i)]

/-- The square root of a real diagonal matrix with nonnegative entries is computed entry by
entry. -/
theorem sqrt_diagonal [DecidableEq ι] {d : ι → ℝ} (hd : 0 ≤ d) :
    CFC.sqrt (diagonal d) = diagonal fun i ↦ √(d i) := by
  simpa using sqrt_diagonal_ofReal (𝕜 := ℝ) hd

/-- The inverse square root of a scalar matrix `c • 1` with real `c` is `(√c)⁻¹ • 1`. Here `⁻¹` is
Lean's totalized matrix inverse; for `c ≤ 0` both sides are `0`. -/
theorem inv_sqrt_smul_one [DecidableEq ι] (c : ℝ) :
    (CFC.sqrt (c • (1 : Matrix ι ι 𝕜)))⁻¹ = (√c)⁻¹ • 1 := by
  rcases le_or_gt c 0 with hc | hc
  · rw [Real.sqrt_eq_zero'.2 hc, _root_.inv_zero, zero_smul]
    rcases hc.eq_or_lt with rfl | hc
    · simp
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
    · exact Subsingleton.elim _ _
    have hnn : ¬0 ≤ c • (1 : Matrix ι ι 𝕜) := fun h ↦ by
      have := (Matrix.nonneg_iff_posSemidef.1 h).diag_nonneg (i := i)
      rw [Matrix.smul_apply, one_apply_eq, RCLike.real_smul_eq_coe_mul, mul_one,
        RCLike.ofReal_nonneg] at this
      exact hc.not_ge this
    rw [CFC.sqrt_of_not_nonneg hnn, inv_zero]
  · rw [CFC.sqrt_smul hc.le, CFC.sqrt_one]
    refine inv_eq_left_inv ?_
    rw [smul_mul_smul, Matrix.one_mul, inv_mul_cancel₀ (Real.sqrt_pos.2 hc).ne', one_smul]

open scoped Classical in
/-- The Euclidean linear maps of a positive-semidefinite matrix and its square root have the same
range. -/
@[simp]
theorem PosSemidef.range_toEuclideanLin_sqrt [DecidableEq ι] {S : Matrix ι ι 𝕜}
    (hS : S.PosSemidef) :
    LinearMap.range (toEuclideanLin (CFC.sqrt S)) = LinearMap.range (toEuclideanLin S) := by
  apply (Submodule.eq_of_le_of_finrank_le ?_ ?_).symm
  · rintro _ ⟨x, rfl⟩
    refine ⟨toEuclideanLin (CFC.sqrt S) x, ?_⟩
    conv_rhs => rw [← CFC.sqrt_mul_sqrt_self S hS.nonneg]
    simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
  · rw [← rank_eq_finrank_range_toEuclideanLin, ← rank_eq_finrank_range_toEuclideanLin,
      hS.rank_sqrt]

namespace PosSemidef

/-- A vector lies in the kernel of the square root of a positive-semidefinite matrix if and only if
it lies in the kernel of the matrix itself. -/
@[simp]
theorem toEuclideanLin_sqrt_eq_zero_iff [DecidableEq ι] {C : Matrix ι ι 𝕜} (hC : C.PosSemidef)
    (v : EuclideanSpace 𝕜 ι) :
    (CFC.sqrt C).toEuclideanLin v = 0 ↔ C.toEuclideanLin v = 0 := by
  have hK := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg C)).isHermitian.eq
  have h := (Matrix.conjTranspose_mul_self_mulVec_eq_zero (CFC.sqrt C) v).symm
  rw [hK, CFC.sqrt_mul_sqrt_self C hC.nonneg] at h
  simpa only [Matrix.toLpLin_apply, WithLp.toLp_eq_zero] using h

/-- The Euclidean linear map of a positive-semidefinite matrix and that of its square root have the
same kernel. -/
@[simp]
theorem ker_toEuclideanLin_sqrt [DecidableEq ι] {C : Matrix ι ι 𝕜} (hC : C.PosSemidef) :
    LinearMap.ker (CFC.sqrt C).toEuclideanLin = LinearMap.ker C.toEuclideanLin := by
  ext v
  exact hC.toEuclideanLin_sqrt_eq_zero_iff v

open scoped Classical in
/-- For positive-semidefinite `C` and any matrix `X`, `CFC.sqrt C * X = 0` if and only if
`C * X = 0`. -/
theorem sqrt_mul_eq_zero_iff {κ : Type*} {C : Matrix ι ι 𝕜} (hC : C.PosSemidef)
    (X : Matrix ι κ 𝕜) :
    CFC.sqrt C * X = 0 ↔ C * X = 0 := by
  have hK := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg C)).isHermitian.eq
  simpa only [hK, CFC.sqrt_mul_sqrt_self C hC.nonneg] using
    (Matrix.conjTranspose_mul_self_mul_eq_zero (CFC.sqrt C) X).symm

open scoped Classical in
/-- For positive-semidefinite `C` and any matrix `X`, `X * CFC.sqrt C = 0` if and only if
`X * C = 0`. -/
theorem mul_sqrt_eq_zero_iff {κ : Type*} {C : Matrix ι ι 𝕜} (hC : C.PosSemidef)
    (X : Matrix κ ι 𝕜) :
    X * CFC.sqrt C = 0 ↔ X * C = 0 := by
  have hK := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg C)).isHermitian.eq
  simpa only [hK, CFC.sqrt_mul_sqrt_self C hC.nonneg] using
    (Matrix.mul_conjTranspose_mul_self_eq_zero (CFC.sqrt C) X).symm

open scoped Classical in
/-- Sandwiching any matrix `M` between copies of `CFC.sqrt C` vanishes if and only if sandwiching
`M` between copies of `C` vanishes, for positive-semidefinite `C`. -/
theorem sqrt_mul_mul_sqrt_eq_zero_iff {C : Matrix ι ι 𝕜} (hC : C.PosSemidef) (M : Matrix ι ι 𝕜) :
    CFC.sqrt C * M * CFC.sqrt C = 0 ↔ C * M * C = 0 := by
  rw [Matrix.mul_assoc, hC.sqrt_mul_eq_zero_iff, ← Matrix.mul_assoc, hC.mul_sqrt_eq_zero_iff]

end PosSemidef

open scoped Classical in
/-- Sandwiching a Hermitian matrix between two copies of a square root gives a Hermitian
matrix. -/
theorem isHermitian_sqrt_mul_mul_sqrt (S : Matrix ι ι 𝕜) {Θ : Matrix ι ι 𝕜}
    (hΘ : Θ.IsHermitian) : (CFC.sqrt S * Θ * CFC.sqrt S).IsHermitian := by
  simpa only [(Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).1.eq] using
    isHermitian_conjTranspose_mul_mul (CFC.sqrt S) hΘ

open scoped Classical in
/-- Sandwiching a positive-semidefinite matrix between two copies of a square root gives a
positive-semidefinite matrix. -/
theorem PosSemidef.sqrt_mul_mul_sqrt (S : Matrix ι ι 𝕜) {Θ : Matrix ι ι 𝕜}
    (hΘ : Θ.PosSemidef) : (CFC.sqrt S * Θ * CFC.sqrt S).PosSemidef := by
  simpa only [(Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).1.eq] using
    hΘ.mul_mul_conjTranspose_same (CFC.sqrt S)

/-- The quadratic form of `Θ` at `CFC.sqrt S x` is the quadratic form of the sandwich
`CFC.sqrt S * Θ * CFC.sqrt S` at `x`. -/
theorem inner_toEuclideanCLM_sqrt_toEuclideanLin [DecidableEq ι] (S Θ : Matrix ι ι 𝕜)
    (x : EuclideanSpace 𝕜 ι) :
    ⟪toEuclideanCLM (𝕜 := 𝕜) (CFC.sqrt S) x,
        Θ.toEuclideanLin (toEuclideanCLM (𝕜 := 𝕜) (CFC.sqrt S) x)⟫_𝕜 =
      ⟪x, (CFC.sqrt S * Θ * CFC.sqrt S).toEuclideanLin x⟫_𝕜 := by
  simp only [← ContinuousLinearMap.coe_coe, coe_toEuclideanCLM_eq_toEuclideanLin,
    inner_toEuclideanLin_toEuclideanLin, (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).1.eq]

open scoped RealInnerProductSpace in
/-- Pulling back an arbitrary real quadratic form along `z ↦ μ + √C z`. The linear
term involves only the symmetric part of the matrix. -/
theorem inner_toEuclideanLin_add_toEuclideanCLM_sqrt [DecidableEq ι] (C A : Matrix ι ι ℝ)
    (μ z : EuclideanSpace ℝ ι) :
    ⟪μ + toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C) z,
        A.toEuclideanLin (μ + toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C) z)⟫ =
      ⟪μ, A.toEuclideanLin μ⟫ +
        (⟪z, (CFC.sqrt C * A * CFC.sqrt C).toEuclideanLin z⟫ +
          ⟪(CFC.sqrt C * (A + Aᴴ)).toEuclideanLin μ, z⟫) := by
  have hs := isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg C)).isHermitian
  have hc : ⟪μ, A.toEuclideanLin ((CFC.sqrt C).toEuclideanLin z)⟫ =
      ⟪(CFC.sqrt C).toEuclideanLin (Aᴴ.toEuclideanLin μ), z⟫ := by
    rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint, hs]
  have hc' : ⟪(CFC.sqrt C).toEuclideanLin z, A.toEuclideanLin μ⟫ =
      ⟪(CFC.sqrt C).toEuclideanLin (A.toEuclideanLin μ), z⟫ := by
    rw [hs, real_inner_comm]
  rw [map_add, inner_add_left, inner_add_right, inner_add_right,
    inner_toEuclideanCLM_sqrt_toEuclideanLin, toEuclideanCLM_apply, hc, hc',
    toLpLin_mul_same 2 (CFC.sqrt C) (A + Aᴴ), LinearMap.comp_apply,
    map_add, LinearMap.add_apply, map_add, inner_add_left]
  ring

/-- The squared length of the `i`th column of the square root `CFC.sqrt S`, as an operator on
`EuclideanSpace 𝕜 ι`, is the `i`th diagonal entry of `CFC.sqrt S * CFC.sqrt S`; this is `S i i`
when `S` is positive semidefinite (`CFC.sqrt_mul_sqrt_self`). -/
theorem norm_sq_toEuclideanCLM_sqrt_single [DecidableEq ι] (S : Matrix ι ι 𝕜) (i : ι) :
    (‖toEuclideanCLM (𝕜 := 𝕜) (CFC.sqrt S) (EuclideanSpace.single i 1)‖ : 𝕜) ^ 2 =
      (CFC.sqrt S * CFC.sqrt S) i i := by
  have hA : IsSelfAdjoint (toEuclideanCLM (n := ι) (𝕜 := 𝕜) (CFC.sqrt S)) :=
    (CFC.sqrt_nonneg S).isSelfAdjoint.map _
  rw [← inner_self_eq_norm_sq_to_K, ← ContinuousLinearMap.adjoint_inner_right, hA.adjoint_eq,
    ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
    EuclideanSpace.inner_single_left]
  simp [mulVec, dotProduct, Matrix.mul_apply]

/-- If the diagonal entries of `S` have real parts at most `a`, then `z ↦ m + √S z` is
`√a`-Lipschitz from the Euclidean norm to the sup norm. It is not assumed that `S` is positive
semidefinite; if it is not, `CFC.sqrt S = 0`. -/
theorem lipschitzWith_add_toEuclideanCLM_sqrt [DecidableEq ι] {S : Matrix ι ι 𝕜} {a : ℝ≥0}
    (m : EuclideanSpace 𝕜 ι) (hS : ∀ i, RCLike.re (S i i) ≤ a) :
    LipschitzWith (NNReal.sqrt a) fun (z : EuclideanSpace 𝕜 ι) (i : ι) ↦
      (m + toEuclideanCLM (𝕜 := 𝕜) (CFC.sqrt S) z) i := by
  set A := toEuclideanCLM (n := ι) (𝕜 := 𝕜) (CFC.sqrt S)
  have hA : IsSelfAdjoint A := (CFC.sqrt_nonneg S).isSelfAdjoint.map _
  -- The `i`th coordinate of `m + A z` is `m i + ⟪A eᵢ, z⟫`.
  have hcoord (i : ι) (z : EuclideanSpace 𝕜 ι) :
      (m + A z) i = m i + inner 𝕜 (A (EuclideanSpace.single i 1)) z := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hA.adjoint_eq,
      EuclideanSpace.inner_single_left]
    simp
  have hlip (i : ι) : LipschitzWith ‖A (EuclideanSpace.single i 1)‖₊ fun z ↦ (m + A z) i := by
    simpa only [hcoord, zero_add, innerSL_apply_apply] using (LipschitzWith.const (m i)).add
      ((innerSL 𝕜 (A (EuclideanSpace.single i 1))).lipschitzWith.weaken
        (innerSL_apply_norm _ _).le)
  refine LipschitzWith.pi fun i ↦ (hlip i).weaken (NNReal.le_sqrt_iff_sq_le.2 ?_)
  rw [← NNReal.coe_le_coe, NNReal.coe_pow, coe_nnNorm]
  -- `‖√S eᵢ‖² = (√S √S)ᵢᵢ`, which is `S i i` when `0 ≤ S` and `0` otherwise, since then `√S = 0`.
  have hnorm := congrArg RCLike.re (norm_sq_toEuclideanCLM_sqrt_single S i)
  rw [← RCLike.ofReal_pow, RCLike.ofReal_re] at hnorm
  rw [hnorm]
  by_cases h : 0 ≤ S
  · rw [CFC.sqrt_mul_sqrt_self S h]
    exact hS i
  · simp [CFC.sqrt_of_not_nonneg h]

/-- For positive-semidefinite `S`, the inverse of the square root squares to the inverse of
`S`. Here `⁻¹` is Lean's totalized matrix inverse, which is `0` on a singular matrix; for singular
`S` both sides are `0`. -/
@[simp]
theorem PosSemidef.inv_sqrt_mul_inv_sqrt [DecidableEq ι] {S : Matrix ι ι 𝕜} (hS : S.PosSemidef) :
    (CFC.sqrt S)⁻¹ * (CFC.sqrt S)⁻¹ = S⁻¹ := by
  rw [← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self S hS.nonneg]

/-- For positive-semidefinite `S`, the trace of the inverse-square-root sandwich is the
trace of `M * S⁻¹`. -/
theorem PosSemidef.trace_inv_sqrt_mul_mul_inv_sqrt [DecidableEq ι] {S : Matrix ι ι 𝕜}
    (hS : S.PosSemidef) (M : Matrix ι ι 𝕜) :
    ((CFC.sqrt S)⁻¹ * M * (CFC.sqrt S)⁻¹).trace = (M * S⁻¹).trace := by
  rw [trace_mul_cycle, hS.inv_sqrt_mul_inv_sqrt, trace_mul_comm]

/-- For positive-semidefinite `S`, the determinant of the inverse-square-root sandwich is
`det M / det S`, including singular `S` with the totalized inverse. -/
theorem PosSemidef.det_inv_sqrt_mul_mul_inv_sqrt [DecidableEq ι] {S : Matrix ι ι 𝕜}
    (hS : S.PosSemidef) (M : Matrix ι ι 𝕜) :
    ((CFC.sqrt S)⁻¹ * M * (CFC.sqrt S)⁻¹).det = M.det / S.det := by
  rw [det_mul_right_comm, hS.inv_sqrt_mul_inv_sqrt, det_mul, det_nonsing_inv,
    Ring.inverse_eq_inv]
  ring

/-- The inverse square root `(CFC.sqrt S)⁻¹` is Hermitian. -/
theorem isHermitian_inv_sqrt [DecidableEq ι] (S : Matrix ι ι 𝕜) : (CFC.sqrt S)⁻¹.IsHermitian :=
  (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.inv

/-- Sandwiching a Hermitian matrix between two copies of an inverse square root gives a Hermitian
matrix. -/
theorem isHermitian_inv_sqrt_mul_mul_inv_sqrt [DecidableEq ι] (S : Matrix ι ι 𝕜)
    {Θ : Matrix ι ι 𝕜} (hΘ : Θ.IsHermitian) :
    ((CFC.sqrt S)⁻¹ * Θ * (CFC.sqrt S)⁻¹).IsHermitian := by
  simpa only [(isHermitian_inv_sqrt S).eq] using
    isHermitian_conjTranspose_mul_mul (CFC.sqrt S)⁻¹ hΘ

/-- For positive-semidefinite `S`, the sandwich `(CFC.sqrt S)⁻¹ * Θ * (CFC.sqrt S)⁻¹` has the
characteristic polynomial of `S⁻¹ * Θ`. -/
theorem PosSemidef.charpoly_inv_sqrt_mul_mul_inv_sqrt [DecidableEq ι] {S : Matrix ι ι 𝕜}
    (hS : S.PosSemidef) (Θ : Matrix ι ι 𝕜) :
    ((CFC.sqrt S)⁻¹ * Θ * (CFC.sqrt S)⁻¹).charpoly = (S⁻¹ * Θ).charpoly := by
  rw [Matrix.mul_assoc, charpoly_mul_comm, Matrix.mul_assoc, hS.inv_sqrt_mul_inv_sqrt,
    charpoly_mul_comm]

/-- For positive-semidefinite `S`, the squared length of `(CFC.sqrt S)⁻¹ x` is the quadratic form
of `S⁻¹` at `x`. Here `⁻¹` is Lean's totalized matrix inverse, which is `0` on a singular matrix;
for singular `S` both sides are `0`. -/
theorem PosSemidef.norm_sq_toEuclideanLin_inv_sqrt [DecidableEq ι] {S : Matrix ι ι 𝕜}
    (hS : S.PosSemidef) (x : EuclideanSpace 𝕜 ι) :
    (‖(CFC.sqrt S)⁻¹.toEuclideanLin x‖ : 𝕜) ^ 2 = ⟪x, S⁻¹.toEuclideanLin x⟫_𝕜 := by
  have hconj : ((CFC.sqrt S)⁻¹)ᴴ * 1 * (CFC.sqrt S)⁻¹ = S⁻¹ := by
    rw [mul_one, (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.inv.eq,
      hS.inv_sqrt_mul_inv_sqrt]
  rw [← inner_self_eq_norm_sq_to_K, ← hconj, ← inner_toEuclideanLin_toEuclideanLin]
  simp

/-- For positive-semidefinite `S`, the pencils of the sandwich `CFC.sqrt S * Θ * CFC.sqrt S` and
of the product `Θ * S` have the same determinant. -/
theorem PosSemidef.det_one_sub_smul_sqrt_mul_mul_sqrt_eq_det_one_sub_smul_mul [DecidableEq ι]
    {S : Matrix ι ι 𝕜} (hS : S.PosSemidef) (Θ : Matrix ι ι 𝕜) (c : 𝕜) :
    (1 - c • (CFC.sqrt S * Θ * CFC.sqrt S)).det = (1 - c • (Θ * S)).det := by
  have hsq : CFC.sqrt S * CFC.sqrt S = S :=
    CFC.sqrt_mul_sqrt_self S hS.nonneg
  rw [← Matrix.smul_mul, det_one_sub_mul_comm, Matrix.mul_smul, ← Matrix.mul_assoc, hsq,
    ← Matrix.smul_mul, det_one_sub_mul_comm, Matrix.mul_smul]

/-- For positive-semidefinite `S`, the sandwich `CFC.sqrt S * Θ * CFC.sqrt S` has the
characteristic polynomial of `S * Θ`. -/
theorem PosSemidef.charpoly_sqrt_mul_mul_sqrt [DecidableEq ι] {S : Matrix ι ι 𝕜}
    (hS : S.PosSemidef) (Θ : Matrix ι ι 𝕜) :
    (CFC.sqrt S * Θ * CFC.sqrt S).charpoly = (S * Θ).charpoly := by
  rw [charpoly_mul_comm, ← Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self S hS.nonneg]

/-- **Spectra of symmetrized products.** For positive-semidefinite `X` and `Y`, the sandwiches
`X^(1/2) Y X^(1/2)` and `Y^(1/2) X Y^(1/2)` have the same characteristic polynomial, that of
`X * Y`. The two sandwiches are different matrices in general, but since their characteristic
polynomials agree, any function of the spectrum takes the same value on both. -/
theorem PosSemidef.charpoly_sqrt_mul_mul_sqrt_comm [DecidableEq ι] {X Y : Matrix ι ι 𝕜}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    (CFC.sqrt X * Y * CFC.sqrt X).charpoly = (CFC.sqrt Y * X * CFC.sqrt Y).charpoly := by
  rw [hX.charpoly_sqrt_mul_mul_sqrt, hY.charpoly_sqrt_mul_mul_sqrt, charpoly_mul_comm]

/-- For positive-semidefinite `X` and `Y`, the pencils of the sandwiches `X^(1/2) Y X^(1/2)` and
`Y^(1/2) X Y^(1/2)` have the same determinant; at `c = 1` this is
`det (1 - X^(1/2) Y X^(1/2)) = det (1 - Y^(1/2) X Y^(1/2))`. -/
theorem PosSemidef.det_one_sub_smul_sqrt_mul_mul_sqrt_comm [DecidableEq ι] {X Y : Matrix ι ι 𝕜}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) (c : 𝕜) :
    (1 - c • (CFC.sqrt X * Y * CFC.sqrt X)).det = (1 - c • (CFC.sqrt Y * X * CFC.sqrt Y)).det := by
  rw [hX.det_one_sub_smul_sqrt_mul_mul_sqrt_eq_det_one_sub_smul_mul,
    hY.det_one_sub_smul_sqrt_mul_mul_sqrt_eq_det_one_sub_smul_mul, ← Matrix.smul_mul,
    det_one_sub_mul_comm, Matrix.mul_smul]

open scoped Classical in
/-- For positive-semidefinite `S`, the trace of the sandwich `CFC.sqrt S * M * CFC.sqrt S` is the
trace of `M * S`. -/
theorem PosSemidef.trace_sqrt_mul_mul_sqrt {S : Matrix ι ι 𝕜} (hS : S.PosSemidef)
    (M : Matrix ι ι 𝕜) :
    (CFC.sqrt S * M * CFC.sqrt S).trace = (M * S).trace := by
  rw [trace_mul_cycle, CFC.sqrt_mul_sqrt_self S hS.nonneg, trace_mul_comm]

open scoped Classical in
/-- For positive-semidefinite `S`, the trace of the square of the sandwich
`CFC.sqrt S * M * CFC.sqrt S` is the trace of `M * S * M * S`. -/
theorem PosSemidef.trace_sqrt_mul_mul_sqrt_mul_self {S : Matrix ι ι 𝕜} (hS : S.PosSemidef)
    (M : Matrix ι ι 𝕜) :
    ((CFC.sqrt S * M * CFC.sqrt S) * (CFC.sqrt S * M * CFC.sqrt S)).trace =
      (M * S * M * S).trace := by
  have hreassoc :
      (CFC.sqrt S * M * CFC.sqrt S) * (CFC.sqrt S * M * CFC.sqrt S) =
        CFC.sqrt S * (M * (CFC.sqrt S * CFC.sqrt S) * M) * CFC.sqrt S := by
    simp only [Matrix.mul_assoc]
  rw [hreassoc, trace_mul_cycle, CFC.sqrt_mul_sqrt_self S hS.nonneg, trace_mul_comm]

/-- For positive-semidefinite `S`, the determinant of the sandwich `CFC.sqrt S * M * CFC.sqrt S`
is `det S * det M`. -/
theorem PosSemidef.det_sqrt_mul_mul_sqrt [DecidableEq ι] {S : Matrix ι ι 𝕜} (hS : S.PosSemidef)
    (M : Matrix ι ι 𝕜) : (CFC.sqrt S * M * CFC.sqrt S).det = S.det * M.det := by
  rw [det_mul_right_comm, CFC.sqrt_mul_sqrt_self S hS.nonneg, det_mul]

/-! ### The scale form of the pencil -/

section PosDef

variable [DecidableEq ι] {S : Matrix ι ι 𝕜}

/-- The square root of a positive-definite matrix has a unit determinant, so it is invertible. -/
theorem PosDef.isUnit_det_sqrt (hS : S.PosDef) : IsUnit (CFC.sqrt S).det :=
  (isUnit_iff_isUnit_det _).1 (hS.isStrictlyPositive.isUnit_cfcSqrt S)

/-- Off the positive definite matrices, the inverse square root is the junk value `0`: the
square root of `S` is invertible only when `S` is positive definite. -/
theorem inv_sqrt_eq_zero_of_not_posDef (hS : ¬S.PosDef) : (CFC.sqrt S)⁻¹ = 0 :=
  nonsing_inv_apply_not_isUnit _ fun h ↦ hS (isStrictlyPositive_iff_posDef.1
    (CFC.isUnit_sqrt_iff_isStrictlyPositive.1 ((isUnit_iff_isUnit_det _).2 h)))

/-- For positive-definite `S` and `Θ`, the sandwich `(CFC.sqrt S)⁻¹ * Θ * (CFC.sqrt S)⁻¹` is
positive definite. -/
theorem PosDef.posDef_inv_sqrt_mul_mul_inv_sqrt (hS : S.PosDef) {Θ : Matrix ι ι 𝕜}
    (hΘ : Θ.PosDef) :
    ((CFC.sqrt S)⁻¹ * Θ * (CFC.sqrt S)⁻¹).PosDef := by
  have hunit : IsUnit (CFC.sqrt S)⁻¹ :=
    isUnit_nonsing_inv_iff.2 ((isUnit_iff_isUnit_det _).2 hS.isUnit_det_sqrt)
  simpa only [(isHermitian_inv_sqrt S).eq] using
    hΘ.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2 hunit)

/-- For positive-definite `S`, the inverse of the sandwich `(CFC.sqrt S)⁻¹ * Θ * (CFC.sqrt S)⁻¹`
has the characteristic polynomial of `Θ⁻¹ * S`. -/
theorem PosDef.charpoly_inv_inv_sqrt_mul_mul_inv_sqrt (hS : S.PosDef) (Θ : Matrix ι ι 𝕜) :
    ((CFC.sqrt S)⁻¹ * Θ * (CFC.sqrt S)⁻¹)⁻¹.charpoly = (Θ⁻¹ * S).charpoly := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hS.isUnit_det_sqrt,
    charpoly_mul_comm, Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg]

/-- The inverse square root varies continuously on the positive definite cone. -/
theorem continuousOn_inv_sqrt_posDef :
    ContinuousOn (fun G : Matrix ι ι 𝕜 ↦ (CFC.sqrt G)⁻¹) {G | G.PosDef} := by
  have hroot : ContinuousOn (CFC.sqrt : Matrix ι ι 𝕜 → Matrix ι ι 𝕜) {G | G.PosDef} := by
    let := Matrix.l2OpNormedAlgebraReal (n := ι) (𝕜 := 𝕜)
    exact CFC.continuousOn_sqrt.mono fun _ h ↦ h.posSemidef.nonneg
  intro G hG
  have hG' : G.PosDef := hG
  have hdet := hG'.isUnit_det_sqrt.ne_zero
  exact (continuousAt_matrix_inv (CFC.sqrt G)
    (by simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hdet)).comp_continuousWithinAt
      (hroot G hG)

/-- **The scale form of the pencil.** For positive-definite `S` and any `X`, the matrix `S⁻¹ - X`
is the congruence of the sandwich pencil `1 - CFC.sqrt S * X * CFC.sqrt S` by `(CFC.sqrt S)⁻¹`. -/
theorem PosDef.inv_sub_eq_conjugate (hS : S.PosDef) (X : Matrix ι ι 𝕜) :
    S⁻¹ - X = (CFC.sqrt S)⁻¹ * (1 - CFC.sqrt S * X * CFC.sqrt S) * (CFC.sqrt S)⁻¹ := by
  have hsp : IsStrictlyPositive S := hS.isStrictlyPositive
  have hroot : (CFC.sqrt S)⁻¹ = CFC.sqrt (Ring.inverse S) := by
    rw [hS.posSemidef.inv_sqrt, Matrix.nonsing_inv_eq_ringInverse]
  have hone : (CFC.sqrt S)⁻¹ * 1 * (CFC.sqrt S)⁻¹ = S⁻¹ := by
    rw [mul_one, hS.posSemidef.inv_sqrt_mul_inv_sqrt]
  have hundo : (CFC.sqrt S)⁻¹ * (CFC.sqrt S * X * CFC.sqrt S) * (CFC.sqrt S)⁻¹ = X := by
    rw [hroot, ← CFC.conjSqrt_apply, ← CFC.conjSqrt_apply,
      CFC.conjSqrt_ringInverse_conjSqrt S X hsp]
  rw [Matrix.mul_sub, Matrix.sub_mul, hone, hundo]

/-- The scale pencil `S⁻¹ - X` is positive definite exactly when the sandwich pencil
`1 - CFC.sqrt S * X * CFC.sqrt S` is. `X` needs no hypothesis: congruence by the invertible
Hermitian matrix `(CFC.sqrt S)⁻¹` transports positive definiteness in both directions. -/
theorem PosDef.posDef_inv_sub_iff (hS : S.PosDef) (X : Matrix ι ι 𝕜) :
    (S⁻¹ - X).PosDef ↔ (1 - CFC.sqrt S * X * CFC.sqrt S).PosDef := by
  have hunit : IsUnit ((CFC.sqrt S)⁻¹ : Matrix ι ι 𝕜) :=
    Matrix.isUnit_nonsing_inv_iff.2 (hS.isStrictlyPositive.isUnit_cfcSqrt S)
  have hstar : star ((CFC.sqrt S)⁻¹ : Matrix ι ι 𝕜) = (CFC.sqrt S)⁻¹ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_nonsing_inv,
      ← Matrix.star_eq_conjTranspose, (CFC.sqrt_nonneg S).star_eq]
  rw [hS.inv_sub_eq_conjugate X]
  nth_rewrite 1 [← hstar]
  exact Matrix.IsUnit.posDef_star_left_conjugate_iff hunit

/-- For positive-definite `S`, the inverse square root whitens `S`:
`(CFC.sqrt S)⁻¹ * S * ((CFC.sqrt S)⁻¹)ᴴ = 1`. Over the reals simp rewrites the conjugate
transpose to the transpose first; `Matrix.PosDef.inv_sqrt_mul_mul_transpose_inv_sqrt` is the form
that applies there. -/
@[simp]
theorem PosDef.inv_sqrt_mul_mul_conjTranspose_inv_sqrt (hS : S.PosDef) :
    (CFC.sqrt S)⁻¹ * S * ((CFC.sqrt S)⁻¹)ᴴ = 1 := by
  rw [(Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.inv.eq, hS.posSemidef.inv_sqrt,
    Matrix.nonsing_inv_eq_ringInverse, ← CFC.conjSqrt_apply,
    CFC.conjSqrt_ringInverse_self S hS.isStrictlyPositive]

/-- The mirror form of `Matrix.PosDef.inv_sqrt_mul_mul_conjTranspose_inv_sqrt`:
`((CFC.sqrt S)⁻¹)ᴴ * S * (CFC.sqrt S)⁻¹ = 1`. -/
@[simp]
theorem PosDef.conjTranspose_inv_sqrt_mul_mul_inv_sqrt (hS : S.PosDef) :
    ((CFC.sqrt S)⁻¹)ᴴ * S * (CFC.sqrt S)⁻¹ = 1 := by
  have hs : ((CFC.sqrt S)⁻¹)ᴴ = (CFC.sqrt S)⁻¹ :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.inv.eq
  simpa only [hs] using hS.inv_sqrt_mul_mul_conjTranspose_inv_sqrt

/-- For positive-definite `S`, its inverse-square-root sandwich of `M` is the identity
exactly when `S = M`. -/
theorem PosDef.inv_sqrt_mul_mul_inv_sqrt_eq_one_iff (hS : S.PosDef) (M : Matrix ι ι 𝕜) :
    (CFC.sqrt S)⁻¹ * M * (CFC.sqrt S)⁻¹ = 1 ↔ S = M := by
  have hunit : IsUnit (CFC.sqrt S)⁻¹ :=
    isUnit_nonsing_inv_iff.2 ((isUnit_iff_isUnit_det _).2 hS.isUnit_det_sqrt)
  have hone : (CFC.sqrt S)⁻¹ * S * (CFC.sqrt S)⁻¹ = 1 := by
    simpa only [(isHermitian_inv_sqrt S).eq] using
      hS.conjTranspose_inv_sqrt_mul_mul_inv_sqrt
  refine ⟨fun he ↦ ?_, ?_⟩
  · exact (hunit.mul_right_inj.1 (hunit.mul_left_inj.1 (he.trans hone.symm))).symm
  · rintro rfl
    exact hone

/-- Over a field with trivial star, such as `ℝ`, the inverse square root whitens a
positive-definite `S` with the transpose: `(CFC.sqrt S)⁻¹ * S * ((CFC.sqrt S)⁻¹)ᵀ = 1`. -/
@[simp]
theorem PosDef.inv_sqrt_mul_mul_transpose_inv_sqrt [TrivialStar 𝕜] (hS : S.PosDef) :
    (CFC.sqrt S)⁻¹ * S * ((CFC.sqrt S)⁻¹)ᵀ = 1 := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hS.inv_sqrt_mul_mul_conjTranspose_inv_sqrt]

/-- The scale form of the pencil, for a scaled perturbation: `S⁻¹ - c • Θ` is the congruence of
`1 - c • (CFC.sqrt S * Θ * CFC.sqrt S)` by `(CFC.sqrt S)⁻¹`. -/
theorem PosDef.inv_sub_smul_eq_conjugate (hS : S.PosDef) (Θ : Matrix ι ι 𝕜) (c : 𝕜) :
    S⁻¹ - c • Θ =
      (CFC.sqrt S)⁻¹ * (1 - c • (CFC.sqrt S * Θ * CFC.sqrt S)) * (CFC.sqrt S)⁻¹ := by
  rw [hS.inv_sub_eq_conjugate (c • Θ), Matrix.mul_smul, Matrix.smul_mul]

/-- The scale pencil `S⁻¹ - c • Θ` is positive definite exactly when the sandwich pencil
`1 - c • (CFC.sqrt S * Θ * CFC.sqrt S)` is. Neither `Θ` nor `c` needs a hypothesis. -/
theorem PosDef.posDef_inv_sub_smul_iff (hS : S.PosDef) (Θ : Matrix ι ι 𝕜) (c : 𝕜) :
    (S⁻¹ - c • Θ).PosDef ↔ (1 - c • (CFC.sqrt S * Θ * CFC.sqrt S)).PosDef := by
  rw [hS.posDef_inv_sub_iff (c • Θ), Matrix.mul_smul, Matrix.smul_mul]

end PosDef

open scoped Classical in
/-- Congruence of a positive-definite matrix `S` by `M` has the rank of `M`:
`(M * S * Mᴴ).rank = M.rank`. -/
theorem PosDef.rank_mul_mul_conjTranspose {m : Type*} [Finite m] {S : Matrix ι ι 𝕜}
    (hS : S.PosDef) (M : Matrix m ι 𝕜) : (M * S * Mᴴ).rank = M.rank := by
  have hh : (CFC.sqrt S).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)).isHermitian
  calc (M * S * Mᴴ).rank = (M * CFC.sqrt S * (M * CFC.sqrt S)ᴴ).rank := by
        conv_lhs => rw [← CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg]
        rw [conjTranspose_mul, hh.eq]
        simp only [Matrix.mul_assoc]
    _ = (M * CFC.sqrt S).rank := rank_self_mul_conjTranspose _
    _ = M.rank := rank_mul_eq_left_of_isUnit_det _ _ hS.isUnit_det_sqrt

/-! ### Spectral norms -/

/-- The sandwich `CFC.sqrt S * Θ * CFC.sqrt S` of a Hermitian matrix `Θ` has spectral norm at most
`‖S * Θ‖`: its nonzero eigenvalues are eigenvalues of `S * Θ`. The left side is `0` unless `S` is
positive semidefinite. -/
theorem IsHermitian.l2_opNorm_sqrt_mul_mul_sqrt_le [DecidableEq ι] {Θ : Matrix ι ι 𝕜}
    (hΘ : Θ.IsHermitian) (S : Matrix ι ι 𝕜) :
    ‖CFC.sqrt S * Θ * CFC.sqrt S‖ ≤ ‖S * Θ‖ := by
  by_cases hS : 0 ≤ S
  swap
  · simp [CFC.sqrt_of_not_nonneg hS]
  have hH := isHermitian_sqrt_mul_mul_sqrt S hΘ
  rw [hH.l2_opNorm_eq_norm_eigenvalues]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_
  rcases eq_or_ne (hH.eigenvalues i) 0 with h0 | h0
  · rw [h0, norm_zero]
    exact norm_nonneg _
  -- `(√S Θ) √S` and `√S (√S Θ) = S Θ` have the same nonzero spectrum.
  have hmem : hH.eigenvalues i ∈ spectrum ℝ (S * Θ) := by
    have h : hH.eigenvalues i ∈ spectrum ℝ (CFC.sqrt S * Θ * CFC.sqrt S) \ {0} :=
      ⟨hH.eigenvalues_mem_spectrum_real i, h0⟩
    rw [spectrum.nonzero_mul_comm, ← Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self S hS] at h
    exact h.1
  let : NormedAlgebra ℝ (Matrix ι ι 𝕜) := Matrix.l2OpNormedAlgebraReal
  exact spectrum.norm_le_norm_of_mem hmem

/-- For all matrices, `‖Q^{1/2} S^{1/2} T‖² ≤ ‖Q‖ ‖S (T Tᴴ)‖` in the spectral norm. The left side
is `0` unless `Q` and `S` are positive semidefinite. -/
theorem l2_opNorm_sqrt_mul_sqrt_mul_sq_le [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Q S : Matrix ι ι 𝕜) (T : Matrix ι κ 𝕜) :
    ‖CFC.sqrt Q * CFC.sqrt S * T‖ ^ 2 ≤ ‖Q‖ * ‖S * (T * Tᴴ)‖ := by
  by_cases hQ : 0 ≤ Q
  swap
  · rw [CFC.sqrt_of_not_nonneg hQ, Matrix.zero_mul, Matrix.zero_mul, norm_zero,
      zero_pow two_ne_zero]
    positivity
  have hroot : ‖CFC.sqrt Q‖ * ‖CFC.sqrt Q‖ = ‖Q‖ := by
    let : NormedAlgebra ℝ (Matrix ι ι 𝕜) := Matrix.l2OpNormedAlgebraReal
    rw [CFC.norm_sqrt Q hQ]
    exact Real.mul_self_sqrt (norm_nonneg Q)
  -- `X Xᴴ = √Q (√S (T Tᴴ) √S) √Q` for `X = √Q √S T`.
  have hXX : (CFC.sqrt Q * CFC.sqrt S * T) * (CFC.sqrt Q * CFC.sqrt S * T)ᴴ =
      CFC.sqrt Q * (CFC.sqrt S * (T * Tᴴ) * CFC.sqrt S) * CFC.sqrt Q := by
    simp only [conjTranspose_mul, conjTranspose_sqrt, Matrix.mul_assoc]
  rw [sq, ← l2_opNorm_mul_conjTranspose_self, hXX]
  calc _ ≤ ‖CFC.sqrt Q‖ * ‖CFC.sqrt S * (T * Tᴴ) * CFC.sqrt S‖ * ‖CFC.sqrt Q‖ := norm_mul₃_le
    _ = ‖Q‖ * ‖CFC.sqrt S * (T * Tᴴ) * CFC.sqrt S‖ := by rw [mul_right_comm, hroot]
    _ ≤ ‖Q‖ * ‖S * (T * Tᴴ)‖ := by
      gcongr
      exact (isHermitian_mul_conjTranspose_self T).l2_opNorm_sqrt_mul_mul_sqrt_le S

/-- **The Loewner bound in the energy scale.** If `W` is positive definite and `W - A` is positive
semidefinite, then `1 - A^{1/2} W⁻¹ A^{1/2}` is positive semidefinite: `A ≤ W` gives
`A^{1/2} W⁻¹ A^{1/2} ≤ 1`. When `A` is not positive semidefinite its square root is `0` and the
statement is `0 ≤ 1`. -/
theorem PosDef.posSemidef_one_sub_sqrt_mul_inv_mul_sqrt [DecidableEq ι] {A W : Matrix ι ι 𝕜}
    (hW : W.PosDef) (hWA : (W - A).PosSemidef) :
    (1 - CFC.sqrt A * W⁻¹ * CFC.sqrt A).PosSemidef := by
  by_cases hA : 0 ≤ A
  swap
  · simpa [CFC.sqrt_of_not_nonneg hA] using PosSemidef.one
  -- Take the Schur complements of the identity and of W in the same block matrix.
  let := invertibleOne (α := Matrix ι ι 𝕜)
  let := hW.isUnit.invertible
  have h := (PosDef.fromBlocks₂₂ 1 (CFC.sqrt A) hW).1
    ((PosDef.fromBlocks₁₁ (CFC.sqrt A) W .one).2 (by
      simpa [CFC.sqrt_mul_sqrt_self A hA] using hWA))
  rwa [conjTranspose_sqrt] at h

/-! ### The square-root factorization over the reals -/

/-- Every positive-definite real matrix is `C * Cᵀ` for an invertible `C`, namely its square
root, which is symmetric. Congruence by that `C` is what absorbs a positive-definite scale
matrix into the positive-definite cone. -/
theorem PosDef.exists_generalLinearGroup_mul_transpose_eq [DecidableEq ι]
    {T : Matrix ι ι ℝ} (hT : T.PosDef) :
    ∃ C : Matrix.GeneralLinearGroup ι ℝ, (C : Matrix ι ι ℝ) * (C : Matrix ι ι ℝ)ᵀ = T := by
  have hsq : CFC.sqrt T * CFC.sqrt T = T := CFC.sqrt_mul_sqrt_self T hT.posSemidef.nonneg
  have htr : (CFC.sqrt T)ᵀ = CFC.sqrt T := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, conjTranspose_sqrt]
  have hdet : (CFC.sqrt T).det ≠ 0 := fun h => by
    have hpos := hT.det_pos
    rw [← hsq, Matrix.det_mul, h, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet, by simpa [htr] using hsq⟩

end Matrix
