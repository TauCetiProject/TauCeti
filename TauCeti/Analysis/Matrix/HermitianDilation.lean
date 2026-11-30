/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HermitianDilation.Basic
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
public import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.InnerProductSpace.HermitianDilation.Norm
import TauCeti.Topology.Instances.Matrix

/-!
# Hermitian dilation of a rectangular matrix

For a rectangular matrix `A : Matrix m p 𝕜`, its Hermitian dilation is the square Hermitian block
matrix `Matrix.hermitianDilation A = fromBlocks 0 Aᴴ A 0` on `p ⊕ m`, matching the coordinate order
of `LinearMap.hermitianDilation` on `A.toEuclideanLin` and of
`TauCeti.Analysis.Matrix.Resolvent.HermitianDilation`.

Conjugation by Mathlib's `PiLp.sumPiLpEquivProdLpPiLp` identifies the Euclidean operator of
`A.hermitianDilation` with `A.toEuclideanLin.hermitianDilation`, so `‖A.hermitianDilation‖ = ‖A‖`
and `sSup (spectrum ℝ A.hermitianDilation) = ‖A‖` (including on empty index types).

## Main definitions

* `Matrix.hermitianDilation`: the Hermitian dilation `fromBlocks 0 Aᴴ A 0` of a rectangular
  matrix `A`.

## Main results

* `Matrix.isHermitian_hermitianDilation`: `A.hermitianDilation` is Hermitian.
* `Matrix.continuous_hermitianDilation`: `A ↦ A.hermitianDilation` is continuous.
* `Matrix.hermitianDilation_mul_self`: `A.hermitianDilation * A.hermitianDilation` is block
  diagonal with blocks `Aᴴ * A` and `A * Aᴴ`.
* `Matrix.toEuclideanLin_hermitianDilation`: conjugation of the Euclidean linear map of
  `A.hermitianDilation` to `LinearMap.hermitianDilation A.toEuclideanLin`.
* `Matrix.l2_opNorm_hermitianDilation`: `‖A.hermitianDilation‖ = ‖A‖`.
* `Matrix.sSup_spectrum_real_hermitianDilation`: `sSup (spectrum ℝ A.hermitianDilation) = ‖A‖`.

## References

* J. A. Tropp, *User-friendly tail bounds for sums of random matrices*, Found. Comput. Math.
  **12** (2012), 389–434, Section 2.6.
-/

public section

namespace Matrix

section Basic

variable {m p α : Type*}

/-- The Hermitian dilation `fromBlocks 0 Aᴴ A 0` of a rectangular matrix `A : Matrix m p α`. -/
noncomputable def hermitianDilation [Zero α] [Star α] (A : Matrix m p α) :
    Matrix (p ⊕ m) (p ⊕ m) α :=
  fromBlocks 0 Aᴴ A 0

/-- Unfolding `Matrix.hermitianDilation` into a block matrix. -/
theorem hermitianDilation_def [Zero α] [Star α] (A : Matrix m p α) :
    A.hermitianDilation = fromBlocks 0 Aᴴ A 0 := by rfl

/-- The upper-left block entries of `A.hermitianDilation` vanish. -/
@[simp]
theorem hermitianDilation_apply_inl_inl [Zero α] [Star α] (A : Matrix m p α) (i j : p) :
    A.hermitianDilation (Sum.inl i) (Sum.inl j) = 0 := by
  simp [hermitianDilation_def]

/-- The upper-right block entries of `A.hermitianDilation` are `star (A j i)`. -/
@[simp]
theorem hermitianDilation_apply_inl_inr [Zero α] [Star α] (A : Matrix m p α) (i : p) (j : m) :
    A.hermitianDilation (Sum.inl i) (Sum.inr j) = star (A j i) := by
  simp [hermitianDilation_def, conjTranspose_apply]

/-- The lower-left block entries of `A.hermitianDilation` are `A i j`. -/
@[simp]
theorem hermitianDilation_apply_inr_inl [Zero α] [Star α] (A : Matrix m p α) (i : m) (j : p) :
    A.hermitianDilation (Sum.inr i) (Sum.inl j) = A i j := by
  simp [hermitianDilation_def]

/-- The lower-right block entries of `A.hermitianDilation` vanish. -/
@[simp]
theorem hermitianDilation_apply_inr_inr [Zero α] [Star α] (A : Matrix m p α) (i j : m) :
    A.hermitianDilation (Sum.inr i) (Sum.inr j) = 0 := by
  simp [hermitianDilation_def]

/-- The Hermitian dilation of the zero matrix is zero. -/
@[simp]
theorem hermitianDilation_zero [AddMonoid α] [StarAddMonoid α] :
    hermitianDilation (0 : Matrix m p α) = 0 := by
  ext i j; cases i <;> cases j <;> simp

/-- Hermitian dilation commutes with negation. -/
@[simp]
theorem hermitianDilation_neg [AddGroup α] [StarAddMonoid α] (A : Matrix m p α) :
    hermitianDilation (-A) = -A.hermitianDilation := by
  ext i j; cases i <;> cases j <;> simp

/-- Hermitian dilation is additive. -/
@[simp]
theorem hermitianDilation_add [AddMonoid α] [StarAddMonoid α] (A B : Matrix m p α) :
    hermitianDilation (A + B) = A.hermitianDilation + B.hermitianDilation := by
  ext i j; cases i <;> cases j <;> simp

/-- Hermitian dilation commutes with subtraction. -/
@[simp]
theorem hermitianDilation_sub [AddGroup α] [StarAddMonoid α] (A B : Matrix m p α) :
    hermitianDilation (A - B) = A.hermitianDilation - B.hermitianDilation := by
  ext i j; cases i <;> cases j <;> simp

/-- Hermitian dilation commutes with scalar multiplication by a trivial-star scalar. -/
@[simp]
theorem hermitianDilation_smul {R : Type*} [Zero α] [Star α] [SMulZeroClass R α]
    [Star R] [TrivialStar R] [StarModule R α] (r : R) (A : Matrix m p α) :
    hermitianDilation (r • A) = r • A.hermitianDilation := by
  ext i j; cases i <;> cases j <;> simp

/-- Hermitian dilation commutes with finite sums. -/
@[simp]
theorem hermitianDilation_sum {ι : Type*} [AddCommMonoid α] [StarAddMonoid α]
    (s : Finset ι) (f : ι → Matrix m p α) :
    (∑ k ∈ s, f k).hermitianDilation = ∑ k ∈ s, (f k).hermitianDilation := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, hermitianDilation_zero]
  | @insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, hermitianDilation_add, ih]

/-- The Hermitian dilation of any rectangular matrix is Hermitian. -/
@[simp]
theorem isHermitian_hermitianDilation [AddMonoid α] [StarAddMonoid α] (A : Matrix m p α) :
    A.hermitianDilation.IsHermitian := by
  rw [hermitianDilation_def]
  exact isHermitian_zero.fromBlocks (conjTranspose_conjTranspose A) isHermitian_zero

/-- The Hermitian dilation map `A ↦ A.hermitianDilation` is continuous. -/
@[continuity, fun_prop]
theorem continuous_hermitianDilation [Zero α] [Star α] [TopologicalSpace α] [ContinuousStar α] :
    Continuous (Matrix.hermitianDilation (m := m) (p := p) (α := α)) :=
  continuous_const.matrix_fromBlocks continuous_id.matrix_conjTranspose continuous_id
    continuous_const

/-- Squaring the Hermitian dilation yields the block diagonal matrix of the two Gram matrices
`Aᴴ * A` and `A * Aᴴ`. -/
theorem hermitianDilation_mul_self [Fintype m] [Fintype p] [NonUnitalSemiring α] [Star α]
    (A : Matrix m p α) :
    A.hermitianDilation * A.hermitianDilation = fromBlocks (Aᴴ * A) 0 0 (A * Aᴴ) := by
  simp [hermitianDilation, fromBlocks_multiply]

end Basic

variable {𝕜 : Type*} [RCLike 𝕜]

open scoped Matrix.Norms.L2Operator

/-- Under `PiLp.sumPiLpEquivProdLpPiLp`, the Euclidean linear map of `A.hermitianDilation` is
conjugate to `LinearMap.hermitianDilation A.toEuclideanLin`. -/
theorem toEuclideanLin_hermitianDilation {m p : Type*} [Fintype m] [Fintype p]
    [DecidableEq m] [DecidableEq p] (A : Matrix m p 𝕜) :
    A.hermitianDilation.toEuclideanLin =
      (PiLp.sumPiLpEquivProdLpPiLp (𝕜 := 𝕜) 2 (fun _ : p ⊕ m ↦ 𝕜)).symm.toLinearEquiv.toLinearMap ∘ₗ
        A.toEuclideanLin.hermitianDilation ∘ₗ
        (PiLp.sumPiLpEquivProdLpPiLp (𝕜 := 𝕜) 2 (fun _ : p ⊕ m ↦ 𝕜)).toLinearEquiv.toLinearMap := by
  refine LinearMap.ext fun v' ↦ ?_
  have hv : v'.ofLp = Sum.elim (v'.ofLp ∘ Sum.inl) (v'.ofLp ∘ Sum.inr) := by
    ext k; cases k <;> rfl
  apply WithLp.ofLp_injective 2
  ext k
  cases k with
  | inl i =>
    have hadj : (A.toEuclideanLin.adjoint (WithLp.toLp 2 (v'.ofLp ∘ Sum.inr))).ofLp i =
        (Aᴴ *ᵥ (v'.ofLp ∘ Sum.inr)) i := by
      simp [← toEuclideanLin_conjTranspose_eq_adjoint, toLpLin_apply]
    simp only [toLpLin_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearIsometryEquiv.coe_toLinearEquiv, LinearMap.hermitianDilation_apply]
    conv_lhs => rw [hv, hermitianDilation_def, fromBlocks_mulVec]
    simpa [Function.comp_def] using hadj.symm
  | inr j =>
    simp only [toLpLin_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearIsometryEquiv.coe_toLinearEquiv, LinearMap.hermitianDilation_apply]
    conv_lhs => rw [hv, hermitianDilation_def, fromBlocks_mulVec]
    simp [Function.comp_def]

/-- The `ℓ²` operator norm of `A.hermitianDilation` equals `‖A‖`. -/
@[simp]
theorem l2_opNorm_hermitianDilation {m p : Type*} [Fintype m] [Fintype p]
    [DecidableEq m] [DecidableEq p] (A : Matrix m p 𝕜) :
    ‖A.hermitianDilation‖ = ‖A‖ := by
  let e := PiLp.sumPiLpEquivProdLpPiLp (𝕜 := 𝕜) 2 (fun _ : p ⊕ m ↦ 𝕜)
  have hD_eq : A.hermitianDilation.toEuclideanLin.toContinuousLinearMap =
      ((e.symm : _ →L[𝕜] _).comp
        A.toEuclideanLin.hermitianDilation.toContinuousLinearMap).comp (e : _ →L[𝕜] _) :=
    ContinuousLinearMap.ext fun v ↦
      congrFun (congrArg DFunLike.coe (toEuclideanLin_hermitianDilation A)) v
  calc
    ‖A.hermitianDilation‖
        = ‖A.hermitianDilation.toEuclideanLin.toContinuousLinearMap‖ := by
      rw [l2_opNorm_def A.hermitianDilation, LinearEquiv.trans_apply]
    _ = ‖A.toEuclideanLin.hermitianDilation.toContinuousLinearMap‖ := by
      rw [hD_eq, ContinuousLinearMap.opNorm_comp_linearIsometryEquiv,
        ContinuousLinearMap.opNorm_linearIsometryEquiv_comp]
    _ = ‖A.toEuclideanLin.toContinuousLinearMap‖ :=
      LinearMap.norm_toContinuousLinearMap_hermitianDilation _
    _ = ‖A‖ := by rw [l2_opNorm_def A, LinearEquiv.trans_apply]

/-- The largest real eigenvalue of `A.hermitianDilation` equals the `ℓ²` operator norm of `A`,
including when `p ⊕ m` is empty (where both sides are `0`). -/
@[simp]
theorem sSup_spectrum_real_hermitianDilation {m p : Type*} [Fintype m] [Fintype p]
    [DecidableEq m] [DecidableEq p] (A : Matrix m p 𝕜) :
    sSup (spectrum ℝ A.hermitianDilation) = ‖A‖ := by
  let D : Matrix (p ⊕ m) (p ⊕ m) 𝕜 := A.hermitianDilation
  let J : (Matrix (p ⊕ m) (p ⊕ m) 𝕜)ˣ :=
    ⟨fromBlocks 1 0 0 (-1), fromBlocks 1 0 0 (-1),
      by simp [fromBlocks_multiply, fromBlocks_one], by simp [fromBlocks_multiply, fromBlocks_one]⟩
  have hD : D.IsHermitian := isHermitian_hermitianDilation A
  have hspec : spectrum ℝ (-D) = spectrum ℝ D := by
    have hJDJ : (J : Matrix (p ⊕ m) (p ⊕ m) 𝕜) * D * (↑J⁻¹ : Matrix (p ⊕ m) (p ⊕ m) 𝕜) = -D := by
      simp [J, D, hermitianDilation_def, fromBlocks_multiply, fromBlocks_neg]
    rw [← hJDJ, spectrum.units_conjugate]
  rw [← l2_opNorm_hermitianDilation A, hD.l2_opNorm_eq_max_sSup_spectrum_real, hspec, max_self]

end Matrix
