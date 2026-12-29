/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Linear systems with a low-rank update

Let `A` and `C` be invertible matrices for which `S = C⁻¹ + V A⁻¹ U` is invertible. The Woodbury
identity (Mathlib's `Matrix.add_mul_mul_inv_eq_sub`) expresses `(A + U C V)⁻¹` by `A⁻¹` and `S⁻¹`.
Applied to a right-hand side of the form `b + U C c` it simplifies: the solution is
`A⁻¹ b + A⁻¹ U S⁻¹ (c - V A⁻¹ b)`, in which `C` enters only through `C⁻¹`. This form has a limit
when `C` tends to infinity.

## Main results

* `Matrix.inv_add_mul_mul_mulVec_add`: this formula for the solution.
* `Matrix.dotProduct_mulVec_sub_dotProduct_inv_add_mul_mul`: for symmetric matrices and `V = Uᵀ`,
  the value `c ⬝ C c - r ⬝ (A + U C Uᵀ)⁻¹ r` at `r = b + U C c`.
* `Matrix.isUnit_det_add_mul_mul`: under these conditions `A + U C V` is invertible.

## References

* R. A. Horn, C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  §0.7.4 (the Sherman–Morrison–Woodbury formula).
-/

public section

namespace Matrix

variable {ι κ R : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [CommRing R]
  {A : Matrix ι ι R} {U : Matrix ι κ R} {C : Matrix κ κ R} {V : Matrix κ ι R}

/-- The vector `A⁻¹ b + A⁻¹ U S⁻¹ (c - V A⁻¹ b)`, with `S = C⁻¹ + V A⁻¹ U`, solves the linear system
with matrix `A + U C V` and right-hand side `b + U C c`. -/
private theorem add_mul_mul_mulVec_eq (hA : IsUnit A.det) (hC : IsUnit C.det)
    (hS : IsUnit (C⁻¹ + V * A⁻¹ * U).det) (b : ι → R) (c : κ → R) :
    (A + U * C * V) *ᵥ (A⁻¹ *ᵥ b + A⁻¹ *ᵥ (U *ᵥ ((C⁻¹ + V * A⁻¹ * U)⁻¹ *ᵥ
      (c - V *ᵥ (A⁻¹ *ᵥ b))))) = b + U *ᵥ (C *ᵥ c) := by
  set S := C⁻¹ + V * A⁻¹ * U with hSdef
  set g := c - V *ᵥ (A⁻¹ *ᵥ b) with hg
  have h1 : S⁻¹ *ᵥ g + C *ᵥ (V *ᵥ (A⁻¹ *ᵥ (U *ᵥ (S⁻¹ *ᵥ g)))) = C *ᵥ g := by
    have h : 1 + C * (V * A⁻¹ * U) = C * S := by rw [hSdef, Matrix.mul_add, mul_nonsing_inv _ hC]
    calc _ = (1 + C * (V * A⁻¹ * U)) *ᵥ (S⁻¹ *ᵥ g) := by
          rw [add_mulVec, one_mulVec]
          simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = _ := by
          rw [h, mulVec_mulVec, Matrix.mul_assoc, mul_nonsing_inv _ hS, Matrix.mul_one]
  have h2 := congrArg (U *ᵥ ·) h1
  simp only [hg, mulVec_add, mulVec_sub] at h2
  simp only [hg, add_mulVec, mulVec_add, ← mulVec_mulVec, mulVec_nonsing_inv_mulVec hA, mulVec_sub]
  linear_combination h2

/-- If `A`, `C` and `C⁻¹ + V A⁻¹ U` are invertible, then so is `A + U C V`. -/
theorem isUnit_det_add_mul_mul (hA : IsUnit A.det) (hC : IsUnit C.det)
    (hS : IsUnit (C⁻¹ + V * A⁻¹ * U).det) : IsUnit (A + U * C * V).det :=
  (isUnit_iff_isUnit_det _).1 <| mulVec_surjective_iff_isUnit.1 fun b ↦
    ⟨_, (add_mul_mul_mulVec_eq hA hC hS b 0).trans (by simp)⟩

/-- **Solution of a linear system with a low-rank update.** If `A`, `C` and `S = C⁻¹ + V A⁻¹ U` are
invertible, then `(A + U C V)⁻¹ (b + U C c) = A⁻¹ b + A⁻¹ U S⁻¹ (c - V A⁻¹ b)`. -/
theorem inv_add_mul_mul_mulVec_add (hA : IsUnit A.det) (hC : IsUnit C.det)
    (hS : IsUnit (C⁻¹ + V * A⁻¹ * U).det) (b : ι → R) (c : κ → R) :
    (A + U * C * V)⁻¹ *ᵥ (b + U *ᵥ (C *ᵥ c)) =
      A⁻¹ *ᵥ b + A⁻¹ *ᵥ (U *ᵥ ((C⁻¹ + V * A⁻¹ * U)⁻¹ *ᵥ (c - V *ᵥ (A⁻¹ *ᵥ b)))) := by
  rw [← add_mul_mul_mulVec_eq hA hC hS b c, mulVec_mulVec,
    nonsing_inv_mul _ (isUnit_det_add_mul_mul hA hC hS), one_mulVec]

/-- **A quadratic form of a low-rank update.** Let `A` and `C` be symmetric, with `A`, `C` and
`S = C⁻¹ + Uᵀ A⁻¹ U` invertible, and put `r = b + U C c` and `g = c - Uᵀ A⁻¹ b`. Then
`cᵀ C c - rᵀ (A + U C Uᵀ)⁻¹ r = gᵀ S⁻¹ g - bᵀ A⁻¹ b`. -/
theorem dotProduct_mulVec_sub_dotProduct_inv_add_mul_mul (hAs : A.IsSymm) (hCs : C.IsSymm)
    (hA : IsUnit A.det) (hC : IsUnit C.det) (hS : IsUnit (C⁻¹ + Uᵀ * A⁻¹ * U).det)
    (b : ι → R) (c : κ → R) :
    c ⬝ᵥ (C *ᵥ c) - (b + U *ᵥ (C *ᵥ c)) ⬝ᵥ ((A + U * C * Uᵀ)⁻¹ *ᵥ (b + U *ᵥ (C *ᵥ c))) =
      (c - Uᵀ *ᵥ (A⁻¹ *ᵥ b)) ⬝ᵥ ((C⁻¹ + Uᵀ * A⁻¹ * U)⁻¹ *ᵥ (c - Uᵀ *ᵥ (A⁻¹ *ᵥ b))) -
        b ⬝ᵥ (A⁻¹ *ᵥ b) := by
  rw [inv_add_mul_mul_mulVec_add hA hC hS]
  set S := C⁻¹ + Uᵀ * A⁻¹ * U with hSdef
  set u := Uᵀ *ᵥ (A⁻¹ *ᵥ b) with hu
  set v := S⁻¹ *ᵥ (c - u)
  have hAi : A⁻¹.IsSymm := hAs.inv
  -- `b ⬝ A⁻¹ U v = u ⬝ v`
  have h1 : b ⬝ᵥ (A⁻¹ *ᵥ (U *ᵥ v)) = u ⬝ᵥ v := by
    rw [hAi.dotProduct_mulVec_comm, hu, dotProduct_comm, dotProduct_comm _ v,
      dotProduct_transpose_mulVec, dotProduct_comm]
  have h2 : C⁻¹ *ᵥ v + Uᵀ *ᵥ (A⁻¹ *ᵥ (U *ᵥ v)) = c - u := by
    have h : S *ᵥ v = c - u := mulVec_nonsing_inv_mulVec hS _
    rw [hSdef, add_mulVec] at h
    simpa only [mulVec_mulVec, Matrix.mul_assoc] using h
  have h3 (y : ι → R) : (U *ᵥ (C *ᵥ c)) ⬝ᵥ y = c ⬝ᵥ (C *ᵥ (Uᵀ *ᵥ y)) := by
    rw [dotProduct_comm, ← dotProduct_transpose_mulVec, dotProduct_comm, hCs.dotProduct_mulVec_comm,
      dotProduct_comm]
  have h4 : C *ᵥ (Uᵀ *ᵥ (A⁻¹ *ᵥ (U *ᵥ v))) = C *ᵥ (c - u) - v := by
    rw [← h2, mulVec_add, mulVec_nonsing_inv_mulVec hC, add_sub_cancel_left]
  rw [add_dotProduct, dotProduct_add, dotProduct_add, h1, h3, h3, h4, ← hu]
  simp only [mulVec_sub, dotProduct_sub, sub_dotProduct]
  ring

end Matrix
