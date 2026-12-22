/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic

/-!
# Semilinear maps and scalar towers

Let `σ : A →+* B` be a ring homomorphism between algebras over `F` and `F'` which restricts to
`τ : F →+* F'` on scalars. A map which is semilinear along `σ` is semilinear along `τ`. The case
`τ = id` is `LinearMap.map_smul_of_tower_of_map_algebraMap`.
-/

public section

/-- A `σ`-semilinear map is semilinear along `τ` for the scalars of `F`, if `σ` restricts to `τ`
on scalars. -/
theorem LinearMap.map_smul_of_tower_of_map_algebraMap_eq {F F' A B M N : Type*} [CommSemiring F]
    [CommSemiring F'] [Semiring A] [Semiring B] [Algebra F A] [Algebra F' B] [AddCommMonoid M]
    [Module A M] [Module F M] [IsScalarTower F A M] [AddCommMonoid N] [Module B N] [Module F' N]
    [IsScalarTower F' B N] {σ : A →+* B} {τ : F →+* F'}
    (hσ : ∀ a, σ (algebraMap F A a) = algebraMap F' B (τ a)) (f : M →ₛₗ[σ] N) (a : F) (x : M) :
    f (a • x) = τ a • f x := by
  rw [← algebraMap_smul A a x, f.map_smulₛₗ, hσ, algebraMap_smul]
