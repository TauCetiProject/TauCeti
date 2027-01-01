/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power
import TauCeti.LinearAlgebra.Matrix.Determinant.Rectangular

/-!
# Slater determinants

The normalized Slater determinant of a finite family of orbitals in a finite-dimensional
one-particle space is an antisymmetric function on configurations. Its inner products are
determinants of overlap matrices, and it transforms naturally under linear maps applied to
every particle.

## Main definitions

* `TauCeti.HartreeFock.slater`: the normalized Slater determinant of a family of orbitals.

## Main results

* `TauCeti.HartreeFock.slater_comp_perm`: antisymmetry of the Slater determinant.
* `TauCeti.HartreeFock.slater_eq_zero_of_apply_eq`: a repeated orbital gives zero.
* `TauCeti.HartreeFock.inner_slater`: the overlap of two Slater determinants.
* `TauCeti.HartreeFock.kroneckerPower_mulVec_slater`: transformation under a linear map applied
  to every particle.
-/

public section

namespace TauCeti.HartreeFock

open Matrix

variable {ι : Type*} {N : ℕ}

/-- The normalized Slater determinant of the orbitals `φ`. In the matrix, rows are indexed by
particles and columns by orbitals. -/
noncomputable def slater (φ : Fin N → ι → ℂ) : (Fin N → ι) → ℂ :=
  fun x ↦ ((Real.sqrt (N.factorial : ℝ))⁻¹ : ℂ) * (Matrix.of fun i j ↦ φ j (x i)).det

/-- The value of a Slater determinant at a configuration. -/
theorem slater_apply (φ : Fin N → ι → ℂ) (x : Fin N → ι) :
    slater φ x =
      ((Real.sqrt (N.factorial : ℝ))⁻¹ : ℂ) * (Matrix.of fun i j ↦ φ j (x i)).det := (rfl)

/-- Permuting the particles multiplies a Slater determinant by the sign of the permutation. -/
theorem slater_comp_perm (φ : Fin N → ι → ℂ) (σ : Equiv.Perm (Fin N)) (x : Fin N → ι) :
    slater φ (x ∘ σ) = Equiv.Perm.sign σ • slater φ x := by
  have h : (Matrix.of fun i j ↦ φ j ((x ∘ σ) i)) =
      (Matrix.of fun i j ↦ φ j (x i)).submatrix σ id := by
    ext i j
    simp only [Matrix.of_apply, Matrix.submatrix_apply, Function.comp_apply, id_eq]
  rw [slater_apply, slater_apply, h, det_permute, Units.smul_def, zsmul_eq_mul]
  ring

/-- The Slater determinant vanishes if two of its orbitals are equal. -/
theorem slater_eq_zero_of_apply_eq {φ : Fin N → ι → ℂ} {i j : Fin N}
    (hij : i ≠ j) (h : φ i = φ j) : slater φ = 0 := by
  ext x
  rw [slater_apply, Matrix.det_zero_of_column_eq (M := Matrix.of fun k l ↦ φ l (x k)) hij
    (fun k ↦ by simp [h]), mul_zero, Pi.zero_apply]

/-- Taking linear combinations of the orbitals multiplies their Slater determinant by the
determinant of the coefficient matrix. -/
theorem slater_sum_smul (φ : Fin N → ι → ℂ) (M : Matrix (Fin N) (Fin N) ℂ) :
    slater (fun j ↦ ∑ k, M k j • φ k) = M.det • slater φ := by
  ext x
  have h : (Matrix.of fun i j ↦ (∑ k, M k j • φ k) (x i)) =
      (Matrix.of fun i k ↦ φ k (x i)) * M := by
    ext i j
    simp [Matrix.mul_apply, Finset.sum_apply, mul_comm]
  simp only [slater_apply, h, det_mul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma normalization :
    star (((Real.sqrt (N.factorial : ℝ))⁻¹ : ℂ)) *
      (((Real.sqrt (N.factorial : ℝ))⁻¹ : ℂ)) * (N.factorial : ℂ) = 1 := by
  have hr : (Real.sqrt (N.factorial : ℝ))⁻¹ * (Real.sqrt (N.factorial : ℝ))⁻¹ *
      (N.factorial : ℝ) = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]
  have hc := congrArg (fun r : ℝ ↦ (r : ℂ)) hr
  simpa using hc

variable [Fintype ι]

/-- The inner product of two Slater determinants is the determinant of the matrix of inner
products of their orbitals. -/
theorem inner_slater (φ ψ : Fin N → ι → ℂ) :
    star (slater φ) ⬝ᵥ slater ψ = (Matrix.of fun i j ↦ star (φ i) ⬝ᵥ ψ j).det := by
  let Φ : Matrix ι (Fin N) ℂ := Matrix.of fun p j ↦ φ j p
  let Ψ : Matrix ι (Fin N) ℂ := Matrix.of fun p j ↦ ψ j p
  have hprod : Φᴴ * Ψ = Matrix.of fun i j ↦ star (φ i) ⬝ᵥ ψ j := by
    ext i j
    simp [Φ, Ψ, Matrix.mul_apply, dotProduct, conjTranspose_apply]
  have hgen := Matrix.factorial_mul_det_mul_eq_sum_det_submatrix_mul_det_submatrix Φᴴ Ψ
  have h : ∑ x : Fin N → ι, star (Matrix.of fun i j ↦ φ j (x i)).det *
      (Matrix.of fun i j ↦ ψ j (x i)).det =
      (N.factorial : ℂ) * (Matrix.of fun i j ↦ star (φ i) ⬝ᵥ ψ j).det := by
    have hcard : (N.factorial : ℂ) = ((Fintype.card (Fin N)).factorial : ℂ) := by
      rw [Fintype.card_fin]
    rw [← hprod, hcard, hgen]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hx : (Matrix.of fun i j ↦ φ j (x i))ᴴ = Φᴴ.submatrix id x := by
      ext i j
      simp [Φ, conjTranspose_apply]
    have hy : Ψ.submatrix x id = Matrix.of fun i j ↦ ψ j (x i) := by
      ext i j
      simp [Ψ]
    rw [← det_conjTranspose, hx, hy]
  calc
    star (slater φ) ⬝ᵥ slater ψ =
        (star (((Real.sqrt (N.factorial : ℝ))⁻¹ : ℂ)) *
          (((Real.sqrt (N.factorial : ℝ))⁻¹ : ℂ))) *
        ∑ x : Fin N → ι, star (Matrix.of fun i j ↦ φ j (x i)).det *
          (Matrix.of fun i j ↦ ψ j (x i)).det := by
      simp only [dotProduct, Pi.star_apply, slater_apply, star_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    _ = _ := by
      rw [h, ← mul_assoc, normalization, one_mul]

/-- Applying a matrix to every particle transforms the Slater determinant of the orbitals into
the Slater determinant of the transformed orbitals. -/
@[simp]
theorem kroneckerPower_mulVec_slater {m : Type*} (A : Matrix m ι ℂ) (φ : Fin N → ι → ℂ) :
    A.kroneckerPower (Fin N) *ᵥ slater φ = slater (fun j ↦ A *ᵥ φ j) := by
  ext x
  have hmat : (Matrix.of fun i j ↦ (A *ᵥ φ j) (x i)) =
      A.submatrix x id * Matrix.of (fun p j ↦ φ j p) := by
    ext i j
    simp [mulVec, dotProduct, Matrix.mul_apply]
  have kronecker_det : ∑ y : Fin N → ι, (∏ i, A (x i) (y i)) *
      (Matrix.of fun i j ↦ φ j (y i)).det =
      (Matrix.of fun i j ↦ (A *ᵥ φ j) (x i)).det := by
    rw [hmat, Matrix.det_mul_eq_sum_prod_mul_det_submatrix]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hrow : (Matrix.of fun p j ↦ φ j p).submatrix y id =
        Matrix.of (fun i j ↦ φ j (y i)) := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.of_apply, id_eq]
    simp only [Matrix.submatrix_apply, id_eq, hrow]
  rw [slater_apply, ← kronecker_det, Finset.mul_sum]
  simp only [Matrix.mulVec, dotProduct, kroneckerPower_apply, slater_apply]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  ring

end TauCeti.HartreeFock
