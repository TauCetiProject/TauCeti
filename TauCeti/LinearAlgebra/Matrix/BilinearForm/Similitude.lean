/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Row and column conventions for similitudes of a bilinear form

A similitude of the bilinear form with Gram matrix `C` can be described by `Mᵀ C M = r C` (acting on
column vectors) or by `M C Mᵀ = r C` (acting on row vectors). For an invertible `C`, the second
condition for `C` is the first one for the inverse Gram matrix `C⁻¹`.

## Main results

* `Matrix.mul_mul_transpose_eq_smul_iff`: `M C Mᵀ = r C` exactly when `Mᵀ C⁻¹ M = r C⁻¹`.
-/

public section

namespace Matrix

/-- **The row and column conventions for similitudes agree.** For an invertible matrix `C` and a
unit `r`, a matrix `M` satisfies `M C Mᵀ = r C` exactly when `Mᵀ C⁻¹ M = r C⁻¹`. -/
theorem mul_mul_transpose_eq_smul_iff {A : Type*} [CommRing A] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {C : Matrix ι ι A} (hC : IsUnit C.det) (M : Matrix ι ι A) (r : Aˣ) :
    M * C * Mᵀ = (r : A) • C ↔ Mᵀ * C⁻¹ * M = (r : A) • C⁻¹ := by
  have key {D N : Matrix ι ι A} (hD : IsUnit D.det) (h : N * D * Nᵀ = (r : A) • D) :
      Nᵀ * D⁻¹ * N = (r : A) • D⁻¹ := by
    have h1 : N * (((r⁻¹ : Aˣ) : A) • (D * Nᵀ * D⁻¹)) = 1 := by
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.smul_mul, smul_smul,
        Units.inv_mul, one_smul, Matrix.mul_nonsing_inv _ hD]
    have h2 := congrArg (fun X ↦ (r : A) • (D⁻¹ * X)) (mul_eq_one_comm.mp h1)
    simpa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hD] using h2
  refine ⟨key hC, fun h ↦ ?_⟩
  have := key (N := Mᵀ) (Matrix.isUnit_nonsing_inv_det C hC) (by rwa [Matrix.transpose_transpose])
  rwa [Matrix.transpose_transpose, Matrix.nonsing_inv_nonsing_inv _ hC] at this

end Matrix
