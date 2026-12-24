/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IterativeMethods.ConjugateGradient
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

/-!
# Preconditioned conjugate gradient iterates

Let `A` be a positive definite matrix and `M` an invertible matrix, the *preconditioner*, for which
systems `M z = r` are cheap to solve. The preconditioned conjugate gradient method for `A x = b`
from `x₀`, with `r₀ = b − A x₀`, searches the affine Krylov space `x₀ + K_k(M⁻¹ A, M⁻¹ r₀)`
of the preconditioned system `M⁻¹ A x = M⁻¹ b` for the point whose error `x − A⁻¹ b` has the least
energy norm `‖·‖_A`. As for `Matrix.IsCGIterate`, this file takes the minimisation property as the
definition, `Matrix.IsPCGIterate A M b x₀ k x`, rather than the recurrence that computes the
iterates.

If `M = C Cᴴ` with `C` invertible, the method is the conjugate gradient method for the
transformed matrix `C⁻¹ A C⁻ᴴ` in the variable `u = Cᴴ x`
(`Matrix.isPCGIterate_iff_isCGIterate`). This holds for every `A`, singular ones included, for
which both sides use the convention `A⁻¹ = 0`.

For positive definite `A` the iterates exist, are unique and are characterised by a Galerkin
condition; these three facts need no assumption on `M`. With the convention `M⁻¹ = 0` for singular
`M`, the only iterate is then `x₀`.

## Main definitions

* `Matrix.IsPCGIterate A M b x₀ k x`: `x` is a `k`-th preconditioned conjugate gradient iterate
  for `A x = b` from `x₀` with preconditioner `M`.

## Main results

* `Matrix.isPCGIterate_iff_isCGIterate`: if `M = C Cᴴ` with `C` invertible, `x` is a `k`-th
  preconditioned iterate for `A x = b` from `x₀` if and only if `Cᴴ x` is a `k`-th conjugate
  gradient iterate for `(C⁻¹ A C⁻ᴴ) u = C⁻¹ b` from `Cᴴ x₀`.
* `Matrix.energyNorm_conjTranspose_mulVec_sub_inv_mulVec`: the change of variables `u = Cᴴ x`
  carries the energy norm of the error for `A x = b` to that for `(C⁻¹ A C⁻ᴴ) u = C⁻¹ b`.
* `Matrix.isPCGIterate_one`: with `M = 1` these are the conjugate gradient iterates.
* `Matrix.isPCGIterate_iff`: for positive definite `A`, the Galerkin characterisation: the residual
  `b − A x` is orthogonal to `K_k(M⁻¹ A, M⁻¹ r₀)`; one direction is
  `Matrix.IsPCGIterate.star_dotProduct_residual_eq_zero`.
* `Matrix.existsUnique_isPCGIterate`: for positive definite `A`, the `k`-th iterate exists and is
  unique.

## References

* Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003, §9.2.1,
  pp. 276–278.
-/

public section

open scoped ComplexOrder

namespace Matrix

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- `x` is a `k`-th preconditioned conjugate gradient iterate for `A x = b` from `x₀` with
preconditioner `M`: it lies in the affine Krylov space `x₀ + K_k(M⁻¹ A, M⁻¹ (b − A x₀))` and the
energy norm `‖·‖_A` of its error `x − A⁻¹ b` is least among the points of that space. -/
def IsPCGIterate (A M : Matrix ι ι 𝕜) (b x₀ : ι → 𝕜) (k : ℕ) (x : ι → 𝕜) : Prop :=
  x - x₀ ∈ krylov (M⁻¹ * A) (M⁻¹ *ᵥ (b - A *ᵥ x₀)) k ∧
    ∀ y, y - x₀ ∈ krylov (M⁻¹ * A) (M⁻¹ *ᵥ (b - A *ᵥ x₀)) k →
      energyNorm A (x - A⁻¹ *ᵥ b) ≤ energyNorm A (y - A⁻¹ *ᵥ b)

variable {A M C : Matrix ι ι 𝕜} {b x₀ x y : ι → 𝕜} {k : ℕ}

/-- Unfolding lemma for `Matrix.IsPCGIterate`. -/
theorem isPCGIterate_def : IsPCGIterate A M b x₀ k x ↔
    x - x₀ ∈ krylov (M⁻¹ * A) (M⁻¹ *ᵥ (b - A *ᵥ x₀)) k ∧
      ∀ y, y - x₀ ∈ krylov (M⁻¹ * A) (M⁻¹ *ᵥ (b - A *ᵥ x₀)) k →
        energyNorm A (x - A⁻¹ *ᵥ b) ≤ energyNorm A (y - A⁻¹ *ᵥ b) :=
  Iff.rfl

/-- A preconditioned conjugate gradient iterate lies in the affine Krylov space
`x₀ + K_k(M⁻¹ A, M⁻¹ (b − A x₀))`. -/
theorem IsPCGIterate.sub_mem_krylov (hx : IsPCGIterate A M b x₀ k x) :
    x - x₀ ∈ krylov (M⁻¹ * A) (M⁻¹ *ᵥ (b - A *ᵥ x₀)) k :=
  hx.1

/-- The error of a preconditioned conjugate gradient iterate has the least energy norm on the
affine Krylov space `x₀ + K_k(M⁻¹ A, M⁻¹ (b − A x₀))`. -/
theorem IsPCGIterate.energyNorm_le (hx : IsPCGIterate A M b x₀ k x)
    (hy : y - x₀ ∈ krylov (M⁻¹ * A) (M⁻¹ *ᵥ (b - A *ᵥ x₀)) k) :
    energyNorm A (x - A⁻¹ *ᵥ b) ≤ energyNorm A (y - A⁻¹ *ᵥ b) :=
  hx.2 y hy

/-- The only `0`-th preconditioned conjugate gradient iterate is the starting vector. -/
@[simp]
theorem isPCGIterate_zero_iff : IsPCGIterate A M b x₀ 0 x ↔ x = x₀ := by
  simp only [isPCGIterate_def, krylov_zero, Submodule.mem_bot, sub_eq_zero]
  exact ⟨And.left, fun h ↦ ⟨h, fun y hy ↦ by rw [h, hy]⟩⟩

/-- With the identity as preconditioner, the preconditioned iterates are the conjugate gradient
iterates. -/
@[simp]
theorem isPCGIterate_one : IsPCGIterate A 1 b x₀ k x ↔ IsCGIterate A b x₀ k x := by
  simp only [isPCGIterate_def, isCGIterate_def, inv_one, Matrix.one_mul, one_mulVec]

/-- If `M = C Cᴴ`, then `Cᴴ` maps the preconditioned Krylov space `K_k(M⁻¹ A, M⁻¹ r₀)` onto the
Krylov space of the transformed system `(C⁻¹ A C⁻ᴴ) u = C⁻¹ b` from `Cᴴ x₀`. For singular `C` both
spaces are zero. -/
private theorem map_conjTranspose_krylov (A C : Matrix ι ι 𝕜) (b x₀ : ι → 𝕜) (k : ℕ) :
    (krylov ((C * Cᴴ)⁻¹ * A) ((C * Cᴴ)⁻¹ *ᵥ (b - A *ᵥ x₀)) k).map Cᴴ.mulVecLin =
      krylov (C⁻¹ * A * (C⁻¹)ᴴ)
        (C⁻¹ *ᵥ b - (C⁻¹ * A * (C⁻¹)ᴴ) *ᵥ (Cᴴ *ᵥ x₀)) k := by
  by_cases hC : IsUnit C
  swap
  · have h : C⁻¹ = 0 := nonsing_inv_eq_ringInverse (A := C) ▸ Ring.inverse_non_unit C hC
    simp [mul_inv_rev, h]
  have hdet : IsUnit (Cᴴ).det := (isUnit_iff_isUnit_det _).1 hC.star
  have hinv : Cᴴ * (C * Cᴴ)⁻¹ = C⁻¹ := by
    rw [mul_inv_rev, mul_nonsing_inv_cancel_left _ _ hdet]
  have hmul : C⁻¹ * A * (C⁻¹)ᴴ * Cᴴ = C⁻¹ * A := by
    rw [conjTranspose_nonsing_inv, nonsing_inv_mul_cancel_right _ _ hdet]
  rw [map_mulVecLin_krylov (by rw [← Matrix.mul_assoc, hinv, hmul]), mulVec_mulVec, hinv,
    mulVec_mulVec, hmul, mulVec_sub, mulVec_mulVec]

/-- **The energy norm of the transformed error.** If `C` is invertible, the error of `Cᴴ z` for the
system `(C⁻¹ A C⁻ᴴ) u = C⁻¹ b` has the same norm, in the energy norm of `C⁻¹ A C⁻ᴴ`, as the error
of `z` for `A x = b` in the energy norm of `A`. This holds for every `A`, with `A⁻¹ = 0` when `A` is
singular. -/
theorem energyNorm_conjTranspose_mulVec_sub_inv_mulVec (hC : IsUnit C)
    (A : Matrix ι ι 𝕜) (b z : ι → 𝕜) :
    energyNorm (C⁻¹ * A * (C⁻¹)ᴴ) (Cᴴ *ᵥ z - (C⁻¹ * A * (C⁻¹)ᴴ)⁻¹ *ᵥ (C⁻¹ *ᵥ b)) =
      energyNorm A (z - A⁻¹ *ᵥ b) := by
  have hdet : IsUnit C.det := (isUnit_iff_isUnit_det _).1 hC
  have hdet' : IsUnit (Cᴴ).det := (isUnit_iff_isUnit_det _).1 hC.star
  have hsol : (C⁻¹ * A * (C⁻¹)ᴴ)⁻¹ * C⁻¹ = Cᴴ * A⁻¹ := by
    rw [mul_inv_rev, mul_inv_rev, conjTranspose_nonsing_inv, nonsing_inv_nonsing_inv _ hdet,
      nonsing_inv_nonsing_inv _ hdet', Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ hdet]
  rw [mulVec_mulVec, hsol, ← mulVec_mulVec, ← mulVec_sub, energyNorm_mul_mul_conjTranspose,
    conjTranspose_nonsing_inv, nonsing_inv_mulVec_mulVec hdet']

/-- **Transformed conjugate gradients.** If `M = C Cᴴ` with `C` invertible, `x` is a `k`-th
preconditioned conjugate gradient iterate for `A x = b` from `x₀` if and only if `Cᴴ x` is a `k`-th
conjugate gradient iterate for `(C⁻¹ A C⁻ᴴ) u = C⁻¹ b` from `Cᴴ x₀`. -/
theorem isPCGIterate_iff_isCGIterate (hC : IsUnit C) (hMC : M = C * Cᴴ) (b x₀ : ι → 𝕜) (k : ℕ)
    (x : ι → 𝕜) :
    IsPCGIterate A M b x₀ k x ↔
      IsCGIterate (C⁻¹ * A * (C⁻¹)ᴴ) (C⁻¹ *ᵥ b) (Cᴴ *ᵥ x₀) k (Cᴴ *ᵥ x) := by
  subst hMC
  have hinj : Function.Injective Cᴴ.mulVec := mulVec_injective_of_isUnit hC.star
  have hsurj : Function.Surjective Cᴴ.mulVec := mulVec_surjective_iff_isUnit.2 hC.star
  have hmem (z : ι → 𝕜) : Cᴴ *ᵥ z - Cᴴ *ᵥ x₀ ∈ krylov (C⁻¹ * A * (C⁻¹)ᴴ)
      (C⁻¹ *ᵥ b - (C⁻¹ * A * (C⁻¹)ᴴ) *ᵥ (Cᴴ *ᵥ x₀)) k ↔
        z - x₀ ∈ krylov ((C * Cᴴ)⁻¹ * A) ((C * Cᴴ)⁻¹ *ᵥ (b - A *ᵥ x₀)) k := by
    simp only [← map_conjTranspose_krylov, ← mulVec_sub, Submodule.mem_map, mulVecLin_apply,
      hinj.eq_iff, exists_eq_right]
  rw [isCGIterate_def, hsurj.forall, isPCGIterate_def]
  simp only [hmem, energyNorm_conjTranspose_mulVec_sub_inv_mulVec hC]

/-- **The Galerkin characterisation.** For positive definite `A`, a point `x` is the `k`-th
preconditioned conjugate gradient iterate if and only if it lies in
`x₀ + K_k(M⁻¹ A, M⁻¹ (b − A x₀))` and its residual `b − A x` is orthogonal to
`K_k(M⁻¹ A, M⁻¹ (b − A x₀))`. -/
theorem isPCGIterate_iff (hA : A.PosDef) :
    IsPCGIterate A M b x₀ k x ↔ x - x₀ ∈ krylov (M⁻¹ * A) (M⁻¹ *ᵥ (b - A *ᵥ x₀)) k ∧
      ∀ v ∈ krylov (M⁻¹ * A) (M⁻¹ *ᵥ (b - A *ᵥ x₀)) k, star v ⬝ᵥ (b - A *ᵥ x) = 0 := by
  rw [isPCGIterate_def]
  refine and_congr_right fun hx ↦ (hA.posSemidef.forall_energyNorm_sub_le_iff hx).trans ?_
  simp only [mulVec_sub_nonsing_inv_mulVec hA.isUnit _ b, dotProduct_neg, neg_eq_zero]

/-- For positive definite `A`, the residual `b − A x` of the `k`-th preconditioned conjugate
gradient iterate is orthogonal to `K_k(M⁻¹ A, M⁻¹ (b − A x₀))`. -/
theorem IsPCGIterate.star_dotProduct_residual_eq_zero (hA : A.PosDef)
    (hx : IsPCGIterate A M b x₀ k x) {v : ι → 𝕜}
    (hv : v ∈ krylov (M⁻¹ * A) (M⁻¹ *ᵥ (b - A *ᵥ x₀)) k) : star v ⬝ᵥ (b - A *ᵥ x) = 0 :=
  ((isPCGIterate_iff hA).1 hx).2 v hv

/-- For positive definite `A` and every `M`, the `k`-th preconditioned conjugate gradient iterate
exists and is unique. -/
theorem existsUnique_isPCGIterate (hA : A.PosDef) (M : Matrix ι ι 𝕜) (b x₀ : ι → 𝕜) (k : ℕ) :
    ∃! x, IsPCGIterate A M b x₀ k x :=
  hA.existsUnique_forall_energyNorm_sub_le (krylov (M⁻¹ * A) (M⁻¹ *ᵥ (b - A *ᵥ x₀)) k) x₀
    (A⁻¹ *ᵥ b)

/-- For positive definite `A`, two `k`-th preconditioned conjugate gradient iterates are equal. -/
theorem IsPCGIterate.unique (hA : A.PosDef) (hx : IsPCGIterate A M b x₀ k x)
    (hy : IsPCGIterate A M b x₀ k y) : x = y :=
  (existsUnique_isPCGIterate hA M b x₀ k).unique hx hy

end Matrix
