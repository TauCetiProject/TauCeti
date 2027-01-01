/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Topology.Instances.Matrix
import TauCeti.Topology.Instances.Matrix

/-!
# Algebra of finite-rank perturbations

Let `A + U Θ V` be a perturbation of a square matrix `A`, where `U` has few columns and `V` few
rows. This file contains identities, over a commutative ring, in which the large matrices enter
only through products with these few columns and rows.

The compressed inverse `V (A + U Θ V)⁻¹ U` is determined by `M = V A⁻¹ U`: it equals
`(1 + M Θ)⁻¹ M`, provided that both `A` and `1 + M Θ` are invertible. For `A = H - z` these are the
compressed resolvents of `H + U Θ V` and `H`. Consequently the limits of compressed inverses along
a family of matrices, whose sizes may vary, determine those of the perturbed matrices.

If `R` is a left inverse of `A`, then `R (A + U Θ V) X - X = R U Θ (V X)` for every matrix `X`. If
the columns of `X` are approximate null vectors of `A + U Θ V`, this recovers `X` from the few
rows `V X`, up to a small error.

## Main results

* `Matrix.mul_inv_add_mul_mul_mul`: the compressed inverse of a perturbation.
* `Matrix.mul_add_mul_mul_mul_sub`: the residual identity.
* `Matrix.conjTranspose_mul_mul_add_mul_mul_mul`,
  `Matrix.conjTranspose_mul_mul_add_mul_mul_mul_sub`: two linear equations for the compression
  `Uᴴ X`, for perturbations `A + U Θ Uᴴ`.
* `Matrix.conjTranspose_mul_add_mul_mul_mul_sub_mul_self`: the Gram matrix of the residual.
* `TauCeti.tendsto_mul_inv_add_mul_mul_mul`: the limit of compressed inverses of perturbations, over
  a topological field.
-/

public section

open Filter Topology

namespace Matrix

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

end Matrix

namespace TauCeti

open Matrix

/-- **Limits of compressed inverses of finite-rank perturbations.** Let the matrices `A k` be
eventually invertible. If `V (A k)⁻¹ U` tends to `M` and `1 + M Θ` is invertible, then
`V (A k + U Θ V)⁻¹ U` tends to `(1 + M Θ)⁻¹ M`. -/
theorem tendsto_mul_inv_add_mul_mul_mul {K κ m : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [ContinuousInv₀ K] [T2Space K] [Fintype m] [DecidableEq m] {l : Filter κ}
    {ι : κ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)] {A : ∀ k, Matrix (ι k) (ι k) K}
    {U : ∀ k, Matrix (ι k) m K} {V : ∀ k, Matrix m (ι k) K} {Θ M : Matrix m m K}
    (hA : ∀ᶠ k in l, IsUnit (A k)) (hM : Tendsto (fun k ↦ V k * (A k)⁻¹ * U k) l (𝓝 M))
    (hdet : (1 + M * Θ).det ≠ 0) :
    Tendsto (fun k ↦ V k * (A k + U k * Θ * V k)⁻¹ * U k) l (𝓝 ((1 + M * Θ)⁻¹ * M)) := by
  have hT := (hM.mul_const Θ).const_add 1
  refine (((continuousAt_id.matrix_inv hdet).tendsto.comp hT).mul hM).congr'
    (((hT.eventually_matrix_det_ne_zero hdet).and hA).mono fun k ⟨hk, hAk⟩ ↦ ?_)
  exact (mul_inv_add_mul_mul_mul hAk ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hk))).symm

end TauCeti
