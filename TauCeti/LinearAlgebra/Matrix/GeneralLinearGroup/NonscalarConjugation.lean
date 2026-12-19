/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Triangular form of a two-by-two matrix for a root of its characteristic polynomial

Let `A` be a two-by-two matrix over a commutative ring `K`, and let `v` be a vector such that `v`
and `A v` form a basis. Let `u` be a root of the characteristic polynomial of `A` in a commutative
`K`-algebra `R`. Then `A` is conjugate over `R` to the matrix with rows `(u, 1)` and
`(0, tr A - u)`. The algebra `R` can have nilpotent elements, and `u` can be a repeated root.

Over a field, such a vector `v` exists exactly when `A` is not a scalar matrix. For a scalar matrix
the conclusion fails, because conjugation does not change the matrix.

## Main results

* `Matrix.exists_isUnit_det_fin_two_of_notMem_range_scalar`: a nonscalar matrix over a field has a
  cyclic vector.
* `Matrix.exists_mul_eq_mul_upperTriangular_fin_two`: the triangular form for a matrix with a
  cyclic vector.
* `Matrix.exists_mul_eq_mul_upperTriangular_fin_two_of_notMem_range_scalar`: the triangular form
  for a nonscalar matrix over a field.
-/

public section

open Polynomial

namespace Matrix

/-- A two-by-two matrix `A` over a field that is not a scalar matrix has a vector `v` such that `v`
and `A v` are linearly independent. -/
theorem exists_isUnit_det_fin_two_of_notMem_range_scalar {K : Type*} [Field K]
    {A : Matrix (Fin 2) (Fin 2) K} (hA : A ∉ Set.range (scalar (Fin 2))) :
    ∃ v : Fin 2 → K, IsUnit (of ![v, A *ᵥ v]).det := by
  by_contra! h
  simp only [isUnit_iff_ne_zero, not_not, det_fin_two, of_apply, cons_val_zero, cons_val_one] at h
  have h₁ := h ![1, 0]
  have h₂ := h ![0, 1]
  have h₃ := h ![1, 1]
  simp only [mulVec, dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one] at h₁ h₂ h₃
  refine hA ⟨A 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination h₂
  · linear_combination -h₁
  · linear_combination -h₃ + h₁ + h₂

/-- Let `A` be a two-by-two matrix with a vector `v` such that `v` and `A v` form a basis. If `u` is
a root of the characteristic polynomial of `A` in a `K`-algebra `R`, then `A` is conjugate over `R`
to the matrix with rows `(u, 1)` and `(0, tr A - u)`. -/
theorem exists_mul_eq_mul_upperTriangular_fin_two {K R : Type*} [CommRing K] [CommRing R]
    [Algebra K R] {A : Matrix (Fin 2) (Fin 2) K} {v : Fin 2 → K}
    (hv : IsUnit (of ![v, A *ᵥ v]).det) {u : R}
    (hu : aeval u A.charpoly = 0) :
    ∃ g : GL (Fin 2) R, A.map (algebraMap K R) * g.val =
      g.val * !![u, 1; 0, algebraMap K R A.trace - u] := by
  nontriviality R
  have : Nontrivial K := (algebraMap K R).domain_nontrivial
  obtain ⟨a, ha⟩ : ∃ a : Fin 2 → Fin 2 → R, ∀ i j, algebraMap K R (A i j) = a i j :=
    ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : Fin 2 → R, ∀ i, algebraMap K R (v i) = x i := ⟨_, fun _ ↦ rfl⟩
  have hu' : u ^ 2 - (a 0 0 + a 1 1) * u + (a 0 0 * a 1 1 - a 0 1 * a 1 0) = 0 := by
    simpa [charpoly_fin_two, trace_fin_two, det_fin_two, ha] using hu
  -- The first column is an eigenvector for `u`, and the second column is `v`.
  let P : Matrix (Fin 2) (Fin 2) R :=
    !![a 0 1 * x 1 - a 1 1 * x 0 + u * x 0, x 0; a 1 0 * x 0 - a 0 0 * x 1 + u * x 1, x 1]
  have hP : IsUnit P.det := by
    have h := (hv.map (algebraMap K R)).neg
    simp only [det_fin_two, of_apply, cons_val_zero, cons_val_one, mulVec, dotProduct,
      Fin.sum_univ_two, map_sub, map_add, map_mul, ha, hx] at h
    convert h using 1
    simp only [P, det_fin_two_of]
    ring
  obtain ⟨g, hg⟩ := (isUnit_iff_isUnit_det P).2 hP
  refine ⟨g, ?_⟩
  rw [hg]
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [P, trace_fin_two, ha]
  · linear_combination -x 0 * hu'
  · ring
  · linear_combination -x 1 * hu'
  · ring

/-- Let `A` be a two-by-two matrix over a field `K` that is not a scalar matrix. If `u` is a root of
the characteristic polynomial of `A` in a `K`-algebra `R`, then `A` is conjugate over `R` to the
matrix with rows `(u, 1)` and `(0, tr A - u)`. -/
theorem exists_mul_eq_mul_upperTriangular_fin_two_of_notMem_range_scalar {K R : Type*} [Field K]
    [CommRing R] [Algebra K R] {A : Matrix (Fin 2) (Fin 2) K}
    (hA : A ∉ Set.range (scalar (Fin 2))) {u : R} (hu : aeval u A.charpoly = 0) :
    ∃ g : GL (Fin 2) R, A.map (algebraMap K R) * g.val =
      g.val * !![u, 1; 0, algebraMap K R A.trace - u] :=
  have ⟨_, hv⟩ := exists_isUnit_det_fin_two_of_notMem_range_scalar hA
  exists_mul_eq_mul_upperTriangular_fin_two hv hu

end Matrix
