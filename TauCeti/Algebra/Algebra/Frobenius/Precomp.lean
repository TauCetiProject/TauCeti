/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import TauCeti.Algebra.Module.LinearMap.Precomp

/-!
# A perfect trace pairing identifies an algebra with its precomposition dual

Let `A` be a commutative algebra over a commutative semiring `R`, and let `ε : A → R` be an
`R`-linear functional whose pairing `(a, b) ↦ ε (a * b)` is perfect. Then `a ↦ (b ↦ ε (a * b))`
is an isomorphism from `A` to `Hom_R(A, R)`. It is `A`-linear when `A` acts on `Hom_R(A, R)` by
precomposition, that is on `TauCeti.Algebra.PrecompLinearMap R A R`.

## Main definitions

* `LinearMap.precompEquivOfIsPerfPair`: the `A`-linear isomorphism `A ≃ Hom_R(A, R)`.
-/

public section

noncomputable section

namespace LinearMap

open TauCeti.Algebra

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  (ε : A →ₗ[R] R) [((mul R A).compr₂ ε).IsPerfPair]

/-- For a functional `ε` whose pairing `(a, b) ↦ ε (a * b)` is perfect, the `A`-linear isomorphism
`a ↦ (b ↦ ε (a * b))` from `A` to `Hom_R(A, R)`, on which `A` acts by precomposition. -/
def precompEquivOfIsPerfPair : A ≃ₗ[A] PrecompLinearMap R A R :=
  { ((mul R A).compr₂ ε).toPerfPair.toEquiv.trans PrecompLinearMap.equivLinearMap.symm with
    map_add' a b := PrecompLinearMap.ext fun c ↦ by simp
    map_smul' a b := PrecompLinearMap.ext fun c ↦ by simp [mul_left_comm, mul_assoc] }

/-- The isomorphism from `A` to `Hom_R(A, R)` sends `a` to the functional `b ↦ ε (a * b)`. -/
@[simp]
theorem precompEquivOfIsPerfPair_apply_apply (a b : A) :
    ε.precompEquivOfIsPerfPair a b = ε (a * b) := by
  simp [precompEquivOfIsPerfPair]

/-- The preimage `a` of a functional `φ` satisfies `ε (a * b) = φ b` for all `b`. -/
@[simp]
theorem apply_precompEquivOfIsPerfPair_symm_mul (φ : PrecompLinearMap R A R) (b : A) :
    ε (ε.precompEquivOfIsPerfPair.symm φ * b) = φ b := by
  rw [← precompEquivOfIsPerfPair_apply_apply, LinearEquiv.apply_symm_apply]

end LinearMap
