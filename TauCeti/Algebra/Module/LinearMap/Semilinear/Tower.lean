/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic

/-!
# Semilinear maps, algebras and scalar towers

Let `σ : A →+* B` be a ring homomorphism between algebras over `F` and `F'` which restricts to
`τ : F →+* F'` on scalars. A map which is semilinear along `σ` is semilinear along `τ`. The case
`τ = id` is `LinearMap.map_smul_of_tower_of_map_algebraMap`. The resulting `τ`-semilinear map is
`LinearMap.restrictScalarsₛₗ`.

A `σ`-semilinear map between algebras that sends `1` to `1` acts on scalars by `σ`
(`LinearMap.map_algebraMap_of_map_one`), and a semilinear map that sends `1` to `0` kills the
scalars (`LinearMap.map_algebraMap_of_map_one_eq_zero`).
-/

public section

section Tower

variable {F F' A B M N : Type*} [CommSemiring F] [CommSemiring F'] [Semiring A] [Semiring B]
  [Algebra F A] [Algebra F' B] [AddCommMonoid M] [Module A M] [Module F M] [IsScalarTower F A M]
  [AddCommMonoid N] [Module B N] [Module F' N] [IsScalarTower F' B N] {σ : A →+* B} {τ : F →+* F'}

/-- A `σ`-semilinear map is semilinear along `τ` for the scalars of `F`, if `σ` restricts to `τ`
on scalars. -/
theorem LinearMap.map_smulₛₗ_of_tower_of_map_algebraMap
    (hσ : ∀ a, σ (algebraMap F A a) = algebraMap F' B (τ a)) (f : M →ₛₗ[σ] N) (a : F) (x : M) :
    f (a • x) = τ a • f x := by
  rw [← algebraMap_smul A a x, f.map_smulₛₗ, hσ, algebraMap_smul]

/-- Restriction of scalars of a semilinear map: a `σ`-semilinear map, as a `τ`-semilinear map, if
`σ` restricts to `τ` on scalars. For linear maps this is `LinearMap.restrictScalars`. If `σ` is
compatible with two `F`-algebra structures, the case `τ = RingHom.id F` gives an `F`-linear map. -/
def LinearMap.restrictScalarsₛₗ (hσ : ∀ a, σ (algebraMap F A a) = algebraMap F' B (τ a))
    (f : M →ₛₗ[σ] N) : M →ₛₗ[τ] N where
  toFun := f
  map_add' := map_add f
  map_smul' := f.map_smulₛₗ_of_tower_of_map_algebraMap hσ

/-- Restriction of scalars does not change the underlying function. -/
@[simp]
theorem LinearMap.coe_restrictScalarsₛₗ (hσ : ∀ a, σ (algebraMap F A a) = algebraMap F' B (τ a))
    (f : M →ₛₗ[σ] N) : ⇑(f.restrictScalarsₛₗ hσ) = f :=
  (rfl)

/-- Restriction of scalars does not change the value at a vector. As for
`LinearMap.restrictScalars_apply`, `simp` proves this by `LinearMap.coe_restrictScalarsₛₗ`. -/
theorem LinearMap.restrictScalarsₛₗ_apply (hσ : ∀ a, σ (algebraMap F A a) = algebraMap F' B (τ a))
    (f : M →ₛₗ[σ] N) (x : M) : f.restrictScalarsₛₗ hσ x = f x :=
  (rfl)

end Tower

/-- A `σ`-semilinear map `f` between algebras with `f 1 = 1` acts on scalars by `σ`. -/
theorem LinearMap.map_algebraMap_of_map_one {R S A B : Type*} [CommSemiring R] [CommSemiring S]
    [Semiring A] [Semiring B] [Algebra R A] [Algebra S B] {σ : R →+* S} (f : A →ₛₗ[σ] B)
    (hf : f 1 = 1) (r : R) : f (algebraMap R A r) = algebraMap S B (σ r) := by
  rw [Algebra.algebraMap_eq_smul_one, f.map_smulₛₗ, hf, Algebra.algebraMap_eq_smul_one]

/-- A semilinear map `f` on an algebra with `f 1 = 0` kills the scalars. For the differential of a
differential graded algebra this is `TauCeti.IsDGAlgebra.map_algebraMap`. -/
theorem LinearMap.map_algebraMap_of_map_one_eq_zero {R S A M : Type*} [CommSemiring R] [Semiring S]
    [Semiring A] [AddCommMonoid M] [Algebra R A] [Module S M] {σ : R →+* S} (f : A →ₛₗ[σ] M)
    (hf : f 1 = 0) (r : R) : f (algebraMap R A r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, f.map_smulₛₗ, hf, smul_zero]
