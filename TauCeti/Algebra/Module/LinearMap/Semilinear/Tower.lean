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
`τ = id` is `LinearMap.map_smul_of_tower_of_map_algebraMap`.

A `σ`-semilinear map between algebras that sends `1` to `1` acts on scalars by `σ`
(`LinearMap.map_algebraMap_of_map_one`).
-/

public section

/-- A `σ`-semilinear map is semilinear along `τ` for the scalars of `F`, if `σ` restricts to `τ`
on scalars. -/
theorem LinearMap.map_smulₛₗ_of_tower_of_map_algebraMap {F F' A B M N : Type*} [CommSemiring F]
    [CommSemiring F'] [Semiring A] [Semiring B] [Algebra F A] [Algebra F' B] [AddCommMonoid M]
    [Module A M] [Module F M] [IsScalarTower F A M] [AddCommMonoid N] [Module B N] [Module F' N]
    [IsScalarTower F' B N] {σ : A →+* B} {τ : F →+* F'}
    (hσ : ∀ a, σ (algebraMap F A a) = algebraMap F' B (τ a)) (f : M →ₛₗ[σ] N) (a : F) (x : M) :
    f (a • x) = τ a • f x := by
  rw [← algebraMap_smul A a x, f.map_smulₛₗ, hσ, algebraMap_smul]

/-- A `σ`-semilinear map `f` between algebras with `f 1 = 1` acts on scalars by `σ`. -/
theorem LinearMap.map_algebraMap_of_map_one {R S A B : Type*} [CommSemiring R] [CommSemiring S]
    [Semiring A] [Semiring B] [Algebra R A] [Algebra S B] {σ : R →+* S} (f : A →ₛₗ[σ] B)
    (hf : f 1 = 1) (r : R) : f (algebraMap R A r) = algebraMap S B (σ r) := by
  rw [Algebra.algebraMap_eq_smul_one, f.map_smulₛₗ, hf, Algebra.algebraMap_eq_smul_one]
