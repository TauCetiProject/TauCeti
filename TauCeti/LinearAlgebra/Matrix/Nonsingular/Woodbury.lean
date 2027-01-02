/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

/-!
# Low-rank updates of matrices

Let `A` and `C` be invertible matrices for which `S = C⁻¹ + V A⁻¹ U` is invertible. The Woodbury
identity (Mathlib's `Matrix.add_mul_mul_inv_eq_sub`) expresses `(A + U C V)⁻¹` by `A⁻¹` and `S⁻¹`.
Applied to a right-hand side of the form `b + U C c` it simplifies: the solution is
`A⁻¹ b + A⁻¹ U S⁻¹ (c - V A⁻¹ b)`, in which `C` enters only through `C⁻¹`. For real matrices, this
has a limit as `C⁻¹ → 0` if `V A⁻¹ U` is invertible.

For a finite-rank perturbation `A + U Θ V` with an arbitrary square matrix `Θ`, the compressed
inverse `V (A + U Θ V)⁻¹ U` is determined by `M = V A⁻¹ U`: it equals `(1 + M Θ)⁻¹ M`, provided that
both `A` and `1 + M Θ` are invertible. If `R` is a left inverse of `A`, then
`R (A + U Θ V) X - X = R U Θ (V X)` for every matrix `X`. If the columns of `X` are approximate null
vectors of `A + U Θ V`, this recovers `X` from the few rows `V X`, up to a small error.

## Main results

* `IsUnit.inv_add_mul_mul_mulVec_add`: this formula for the solution.
* `Matrix.IsSymm.dotProduct_mulVec_sub_dotProduct_inv_add_mul_mul`: for symmetric matrices
  and `V = Uᵀ`, the value `c ⬝ C c - r ⬝ (A + U C Uᵀ)⁻¹ r` at `r = b + U C c`.
* `Matrix.mul_inv_add_mul_mul_mul`: the compressed inverse of a perturbation.
* `Matrix.mul_add_mul_mul_mul_sub`: the residual identity.
* `Matrix.conjTranspose_mul_mul_add_mul_mul_mul`,
  `Matrix.conjTranspose_mul_mul_add_mul_mul_mul_sub`: two linear equations for the compression
  `Uᴴ X`, for perturbations `A + U Θ Uᴴ`.
* `Matrix.conjTranspose_mul_add_mul_mul_mul_sub_mul_self`: the Gram matrix of the residual.

## References

* R. A. Horn, C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  §0.7.4 (the Sherman–Morrison–Woodbury formula).
-/

public section

namespace Matrix

variable {ι κ R : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [CommRing R]
  {A : Matrix ι ι R} {U : Matrix ι κ R} {C : Matrix κ κ R} {V : Matrix κ ι R}

private theorem woodbury_correction (hC : IsUnit C.det)
    (hS : IsUnit (C⁻¹ + V * A⁻¹ * U).det) (g : κ → R) :
    let v := (C⁻¹ + V * A⁻¹ * U)⁻¹ *ᵥ g
    v + C *ᵥ (V *ᵥ (A⁻¹ *ᵥ (U *ᵥ v))) = C *ᵥ g := by
  intro v
  have h : (C⁻¹ + V * A⁻¹ * U) *ᵥ v = g := mulVec_nonsing_inv_mulVec hS _
  rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec] at h
  rw [← h, mulVec_add, mulVec_nonsing_inv_mulVec hC]

/-- The vector `A⁻¹ b + A⁻¹ U S⁻¹ (c - V A⁻¹ b)`, with `S = C⁻¹ + V A⁻¹ U`, solves the linear system
with matrix `A + U C V` and right-hand side `b + U C c`. -/
private theorem add_mul_mul_mulVec_eq (hA : IsUnit A.det) (hC : IsUnit C.det)
    (hS : IsUnit (C⁻¹ + V * A⁻¹ * U).det) (b : ι → R) (c : κ → R) :
    (A + U * C * V) *ᵥ (A⁻¹ *ᵥ b + A⁻¹ *ᵥ (U *ᵥ ((C⁻¹ + V * A⁻¹ * U)⁻¹ *ᵥ
      (c - V *ᵥ (A⁻¹ *ᵥ b))))) = b + U *ᵥ (C *ᵥ c) := by
  set g := c - V *ᵥ (A⁻¹ *ᵥ b) with hg
  have h1 := woodbury_correction hC hS g
  have h2 := congrArg (U *ᵥ ·) h1
  simp only [hg, mulVec_add, mulVec_sub] at h2
  simp only [hg, add_mulVec, mulVec_add, ← mulVec_mulVec, mulVec_nonsing_inv_mulVec hA, mulVec_sub]
  linear_combination h2

/-- **Solution of a linear system with a low-rank update.** If `A`, `C` and `S = C⁻¹ + V A⁻¹ U` are
invertible, then `(A + U C V)⁻¹ (b + U C c) = A⁻¹ b + A⁻¹ U S⁻¹ (c - V A⁻¹ b)`. -/
theorem _root_.IsUnit.inv_add_mul_mul_mulVec_add (hA : IsUnit A.det) (hC : IsUnit C.det)
    (hS : IsUnit (C⁻¹ + V * A⁻¹ * U).det) (b : ι → R) (c : κ → R) :
    (A + U * C * V)⁻¹ *ᵥ (b + U *ᵥ (C *ᵥ c)) =
      A⁻¹ *ᵥ b + A⁻¹ *ᵥ (U *ᵥ ((C⁻¹ + V * A⁻¹ * U)⁻¹ *ᵥ (c - V *ᵥ (A⁻¹ *ᵥ b)))) := by
  let := invertibleOfIsUnitDet A hA
  let := invertibleOfIsUnitDet C hC
  let : Invertible (⅟C + V * ⅟A * U) := invertibleOfIsUnitDet _ hS
  let := invertibleAddMulMul A U C V
  exact inv_mulVec_eq_vec (add_mul_mul_mulVec_eq hA hC hS b c).symm

/-- **A quadratic form of a low-rank update.** Let `A` and `C` be symmetric, with `A`, `C` and
`S = C⁻¹ + Uᵀ A⁻¹ U` invertible, and put `r = b + U C c` and `g = c - Uᵀ A⁻¹ b`. Then
`cᵀ C c - rᵀ (A + U C Uᵀ)⁻¹ r = gᵀ S⁻¹ g - bᵀ A⁻¹ b`. -/
theorem IsSymm.dotProduct_mulVec_sub_dotProduct_inv_add_mul_mul (hAs : A.IsSymm) (hCs : C.IsSymm)
    (hA : IsUnit A.det) (hC : IsUnit C.det) (hS : IsUnit (C⁻¹ + Uᵀ * A⁻¹ * U).det)
    (b : ι → R) (c : κ → R) :
    c ⬝ᵥ (C *ᵥ c) - (b + U *ᵥ (C *ᵥ c)) ⬝ᵥ ((A + U * C * Uᵀ)⁻¹ *ᵥ (b + U *ᵥ (C *ᵥ c))) =
      (c - Uᵀ *ᵥ (A⁻¹ *ᵥ b)) ⬝ᵥ ((C⁻¹ + Uᵀ * A⁻¹ * U)⁻¹ *ᵥ (c - Uᵀ *ᵥ (A⁻¹ *ᵥ b))) -
        b ⬝ᵥ (A⁻¹ *ᵥ b) := by
  rw [hA.inv_add_mul_mul_mulVec_add hC hS]
  set S := C⁻¹ + Uᵀ * A⁻¹ * U
  set u := Uᵀ *ᵥ (A⁻¹ *ᵥ b) with hu
  set v := S⁻¹ *ᵥ (c - u)
  have hAi : A⁻¹.IsSymm := hAs.inv
  have hU (x : κ → R) (y : ι → R) : (U *ᵥ x) ⬝ᵥ y = (Uᵀ *ᵥ y) ⬝ᵥ x := by
    simpa only [dotProduct_comm] using (dotProduct_transpose_mulVec U x y).symm
  -- `b ⬝ A⁻¹ U v = u ⬝ v`
  have h1 : b ⬝ᵥ (A⁻¹ *ᵥ (U *ᵥ v)) = u ⬝ᵥ v := by
    rw [hAi.dotProduct_mulVec_comm, hU, hu]
  have h3 (y : ι → R) : (U *ᵥ (C *ᵥ c)) ⬝ᵥ y = c ⬝ᵥ (C *ᵥ (Uᵀ *ᵥ y)) := by
    rw [hU, hCs.dotProduct_mulVec_comm]
  have h4 : C *ᵥ (Uᵀ *ᵥ (A⁻¹ *ᵥ (U *ᵥ v))) = C *ᵥ (c - u) - v := by
    exact eq_sub_of_add_eq' (woodbury_correction hC hS (c - u))
  rw [add_dotProduct, dotProduct_add, dotProduct_add, h1, h3, h3, h4, ← hu]
  simp only [mulVec_sub, dotProduct_sub, sub_dotProduct]
  ring

/-! ### Compressions of finite-rank perturbations

Here `U` has few columns and `V` few rows. In the following identities the large matrices enter only
through products with these few columns and rows. -/

section Compression

variable {n m q α : Type*} [Fintype n] [Fintype m]

/-- **The compressed inverse of a finite-rank perturbation.** If `A` and `1 + V A⁻¹ U Θ` are
invertible, then `V (A + U Θ V)⁻¹ U = (1 + V A⁻¹ U Θ)⁻¹ (V A⁻¹ U)`. This is a form of the Woodbury
identity. -/
theorem mul_inv_add_mul_mul_mul [CommRing α] [DecidableEq n] [DecidableEq m] {A : Matrix n n α}
    {U : Matrix n m α} {Θ : Matrix m m α} {V : Matrix m n α} (hA : IsUnit A)
    (h : IsUnit (1 + V * A⁻¹ * U * Θ)) :
    V * (A + U * Θ * V)⁻¹ * U = (1 + V * A⁻¹ * U * Θ)⁻¹ * (V * A⁻¹ * U) := by
  have hW := add_mul_mul_inv_eq_sub A (U * Θ) 1 V hA isUnit_one
    (by simpa only [inv_one, Matrix.mul_assoc] using h)
  have hT := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 h)
  rw [Matrix.mul_one, inv_one, ← Matrix.mul_assoc (V * A⁻¹)] at hW
  rw [hW]
  set N := V * A⁻¹ * U with hN
  calc V * (A⁻¹ - A⁻¹ * (U * Θ) * (1 + N * Θ)⁻¹ * V * A⁻¹) * U
      = N - N * Θ * (1 + N * Θ)⁻¹ * N := by
        simp only [hN, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = (1 - ((1 + N * Θ) * (1 + N * Θ)⁻¹ - (1 + N * Θ)⁻¹)) * N := by
        simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, add_sub_cancel_left]
    _ = (1 + N * Θ)⁻¹ * N := by rw [hT, sub_sub_cancel]

/-- **The residual identity for a finite-rank perturbation.** If `R` is a left inverse of `A`, then
`R (A + U Θ V) X - X = R U Θ (V X)` for every matrix `X`. -/
theorem mul_add_mul_mul_mul_sub [Ring α] [DecidableEq n] {A R : Matrix n n α} (h : R * A = 1)
    (U : Matrix n m α) (Θ : Matrix m m α) (V : Matrix m n α) (X : Matrix n q α) :
    R * ((A + U * Θ * V) * X) - X = R * U * (Θ * (V * X)) := by
  rw [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_assoc, h, Matrix.one_mul, add_sub_cancel_left]
  simp only [Matrix.mul_assoc]

/-- A linear equation for the compression `Uᴴ X` of any matrix `X`, from
`Matrix.mul_add_mul_mul_mul_sub`. Here `R` is a Hermitian left inverse of `A`. The left-hand side
contains `(A + U Θ Uᴴ) X`, and `U` only in the product `R U`. -/
theorem conjTranspose_mul_mul_add_mul_mul_mul [Ring α] [StarRing α] [DecidableEq n]
    {A R : Matrix n n α} (h : R * A = 1) (hR : R.IsHermitian) (U : Matrix n m α)
    (Θ : Matrix m m α) (X : Matrix n q α) :
    (R * U)ᴴ * ((A + U * Θ * Uᴴ) * X) = Uᴴ * X + Uᴴ * R * U * (Θ * (Uᴴ * X)) := by
  rw [conjTranspose_mul, hR.eq, Matrix.mul_assoc,
    sub_eq_iff_eq_add'.1 (mul_add_mul_mul_mul_sub h U Θ Uᴴ X), Matrix.mul_add]
  simp only [Matrix.mul_assoc]

/-- A second linear equation for the compression `Uᴴ X` of any matrix `X`, from
`Matrix.mul_add_mul_mul_mul_sub`, whose coefficient is `Uᴴ R² U`. Here `R` is a Hermitian left
inverse of `A`. -/
theorem conjTranspose_mul_mul_add_mul_mul_mul_sub [Ring α] [StarRing α] [DecidableEq n]
    {A R : Matrix n n α} (h : R * A = 1) (hR : R.IsHermitian) (U : Matrix n m α)
    (Θ : Matrix m m α) (X : Matrix n q α) :
    (R * U)ᴴ * (R * ((A + U * Θ * Uᴴ) * X) - X) = Uᴴ * (R * R) * U * (Θ * (Uᴴ * X)) := by
  rw [mul_add_mul_mul_mul_sub h, conjTranspose_mul, hR.eq]
  simp only [Matrix.mul_assoc]

/-- **The Gram matrix of the residual.** If `R` is a Hermitian left inverse of `A`, then the Gram
matrix of `R (A + U Θ Uᴴ) X - X` is that of `Θ (Uᴴ X)` with respect to the form `Uᴴ R² U`. -/
theorem conjTranspose_mul_add_mul_mul_mul_sub_mul_self [Ring α] [StarRing α] [DecidableEq n]
    {A R : Matrix n n α} (h : R * A = 1) (hR : R.IsHermitian) (U : Matrix n m α)
    (Θ : Matrix m m α) (X : Matrix n q α) :
    (R * ((A + U * Θ * Uᴴ) * X) - X)ᴴ * (R * ((A + U * Θ * Uᴴ) * X) - X) =
      (Θ * (Uᴴ * X))ᴴ * (Uᴴ * (R * R) * U) * (Θ * (Uᴴ * X)) := by
  rw [mul_add_mul_mul_mul_sub h, conjTranspose_mul (R * U), conjTranspose_mul R, hR.eq]
  simp only [Matrix.mul_assoc]

end Compression

end Matrix
