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
import Mathlib.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.VecMulVec

/-!
# Orbital densities and orthonormal families

The orbital density of a finite family of vectors is the sum of the corresponding rank-one
operators. It is Hermitian, and for an orthonormal family it is the orthogonal projection onto
the span of the family.

## Main definitions

* `TauCeti.HartreeFock.IsOrthonormal`: orthonormality of a family for the inner product
  `star x ⬝ᵥ y`.
* `TauCeti.HartreeFock.orbitalDensity`: the sum of the rank-one operators of a family of orbitals.

## Main results

* `TauCeti.HartreeFock.isOrthonormal_iff_orthonormal`: comparison with Mathlib's `Orthonormal`.
* `TauCeti.HartreeFock.isHermitian_orbitalDensity`: every orbital density is Hermitian.
* `TauCeti.HartreeFock.orbitalDensity_mul_self`: the density of an orthonormal family is idempotent.
-/

public section

namespace TauCeti.HartreeFock

open Matrix

variable {ι : Type*} {N : ℕ}

/-- A family of one-particle vectors is orthonormal for the inner product `star x ⬝ᵥ y`. -/
def IsOrthonormal [Fintype ι] {κ : Type*} [DecidableEq κ] (φ : κ → ι → ℂ) : Prop :=
  ∀ i j, star (φ i) ⬝ᵥ φ j = if i = j then 1 else 0

/-- A family is orthonormal when the inner products of its members are the Kronecker delta. -/
theorem isOrthonormal_iff [Fintype ι] {κ : Type*} [DecidableEq κ] {φ : κ → ι → ℂ} :
    IsOrthonormal φ ↔ ∀ i j, star (φ i) ⬝ᵥ φ j = if i = j then 1 else 0 := by
  rfl

/-- A family is orthonormal exactly when the corresponding Euclidean vectors form an orthonormal
family in the sense of Mathlib. -/
theorem isOrthonormal_iff_orthonormal [Fintype ι] {κ : Type*} [DecidableEq κ]
    {φ : κ → ι → ℂ} :
    IsOrthonormal φ ↔ Orthonormal ℂ (WithLp.toLp 2 ∘ φ) := by
  rw [isOrthonormal_iff, orthonormal_iff_ite]
  refine forall₂_congr fun i j ↦ ?_
  simp only [Function.comp_apply, EuclideanSpace.inner_toLp_toLp]
  rw [dotProduct_comm]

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
    orbitalDensity φ *ᵥ v = ∑ i, (star (φ i) ⬝ᵥ v) • φ i :=
  Matrix.sum_vecMulVec_mulVec φ (fun i ↦ star (φ i)) v

/-- Inner products with the orbitals of an orthonormal family are unchanged by applying its
density. -/
theorem inner_orbitalDensity {φ : Fin N → ι → ℂ}
    (hφ : IsOrthonormal φ) (k : Fin N) (v : ι → ℂ) :
    star (φ k) ⬝ᵥ (orbitalDensity φ *ᵥ v) = star (φ k) ⬝ᵥ v := by
  have hφ := isOrthonormal_iff.mp hφ
  simp [dotProduct_sum, dotProduct_smul, hφ]

/-- The density of an orthonormal family fixes each of its orbitals. -/
theorem orbitalDensity_mulVec_self {φ : Fin N → ι → ℂ}
    (hφ : IsOrthonormal φ) (j : Fin N) :
    orbitalDensity φ *ᵥ φ j = φ j := by
  have hφ := isOrthonormal_iff.mp hφ
  simp [hφ]

/-- The density of an orthonormal family is an idempotent matrix. -/
theorem orbitalDensity_mul_self {φ : Fin N → ι → ℂ}
    (hφ : IsOrthonormal φ) :
    orbitalDensity φ * orbitalDensity φ = orbitalDensity φ := by
  rw [Matrix.ext_iff_mulVec]
  intro v
  rw [← mulVec_mulVec]
  calc
    orbitalDensity φ *ᵥ (orbitalDensity φ *ᵥ v) =
        ∑ i, (star (φ i) ⬝ᵥ (orbitalDensity φ *ᵥ v)) • φ i := orbitalDensity_mulVec _ _
    _ = ∑ i, (star (φ i) ⬝ᵥ v) • φ i := by
      simp only [inner_orbitalDensity hφ]
    _ = orbitalDensity φ *ᵥ v := (orbitalDensity_mulVec _ _).symm

end TauCeti.HartreeFock
