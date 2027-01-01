/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Analysis.InnerProductSpace.PiL2

/-!
# Orbital densities and orthonormal families

The orbital density of a finite family of vectors is the sum of the corresponding rank-one
operators. It is Hermitian, and for an orthonormal family it is the orthogonal projection onto
the span of the family.

## Main definitions

* `TauCeti.HartreeFock.orbitalDensity`: the sum of the rank-one operators of a family of orbitals.

## Main results

* `TauCeti.HartreeFock.isHermitian_orbitalDensity`: every orbital density is Hermitian.
* `TauCeti.HartreeFock.orbitalDensity_mul_self`: the density of an orthonormal family is idempotent.
-/

public section

namespace TauCeti.HartreeFock

open Matrix

variable {ι : Type*} {N : ℕ}

/-- The sum of the rank-one operators `v ↦ ⟨φ i, v⟩ φ i`, where `⟨u, v⟩ = star u ⬝ᵥ v`. -/
def orbitalDensity (φ : Fin N → ι → ℂ) : Matrix ι ι ℂ :=
  ∑ i, vecMulVec (φ i) (star (φ i))

/-- The orbital density as a sum of rank-one matrices. -/
theorem orbitalDensity_def (φ : Fin N → ι → ℂ) :
    orbitalDensity φ = ∑ i, vecMulVec (φ i) (star (φ i)) := (rfl)

/-- The orbital density of any family is a Hermitian matrix. -/
theorem isHermitian_orbitalDensity (φ : Fin N → ι → ℂ) : (orbitalDensity φ).IsHermitian := by
  rw [IsHermitian, orbitalDensity_def, conjTranspose_sum]
  simp [conjTranspose_vecMulVec]

variable [Fintype ι]

/-- The orbital density acts by `v ↦ ∑ i, ⟨φ i, v⟩ • φ i`. -/
@[simp]
theorem orbitalDensity_mulVec (φ : Fin N → ι → ℂ) (v : ι → ℂ) :
    orbitalDensity φ *ᵥ v = ∑ i, (star (φ i) ⬝ᵥ v) • φ i := by
  simp [orbitalDensity_def, sum_mulVec, vecMulVec_mulVec]

/-- Inner products with the orbitals of an orthonormal family are unchanged by applying its
density. -/
theorem star_dotProduct_orbitalDensity_mulVec {φ : Fin N → ι → ℂ}
    (hφ : Orthonormal ℂ (fun i ↦ WithLp.toLp 2 (φ i))) (k : Fin N) (v : ι → ℂ) :
    star (φ k) ⬝ᵥ (orbitalDensity φ *ᵥ v) = star (φ k) ⬝ᵥ v := by
  have hφ := EuclideanSpace.orthonormal_toLp_iff_star_dotProduct.mp hφ
  simp [dotProduct_sum, dotProduct_smul, hφ]

/-- The density of an orthonormal family fixes each of its orbitals. -/
theorem orbitalDensity_mulVec_self {φ : Fin N → ι → ℂ}
    (hφ : Orthonormal ℂ (fun i ↦ WithLp.toLp 2 (φ i))) (j : Fin N) :
    orbitalDensity φ *ᵥ φ j = φ j := by
  have hφ := EuclideanSpace.orthonormal_toLp_iff_star_dotProduct.mp hφ
  simp [hφ]

/-- The density of an orthonormal family is an idempotent matrix. -/
theorem orbitalDensity_mul_self {φ : Fin N → ι → ℂ}
    (hφ : Orthonormal ℂ (fun i ↦ WithLp.toLp 2 (φ i))) :
    orbitalDensity φ * orbitalDensity φ = orbitalDensity φ := by
  rw [Matrix.ext_iff_mulVec]
  intro v
  rw [← mulVec_mulVec]
  calc
    orbitalDensity φ *ᵥ (orbitalDensity φ *ᵥ v) =
        ∑ i, (star (φ i) ⬝ᵥ (orbitalDensity φ *ᵥ v)) • φ i := orbitalDensity_mulVec _ _
    _ = ∑ i, (star (φ i) ⬝ᵥ v) • φ i := by
      simp only [star_dotProduct_orbitalDensity_mulVec hφ]
    _ = orbitalDensity φ *ᵥ v := (orbitalDensity_mulVec _ _).symm

end TauCeti.HartreeFock
