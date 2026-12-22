/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# The multipliers of a linear map that act by scalars

Let `ψ : B → N` be an `S`-linear map on an `S`-algebra. The elements `x` of `B` for which there is a
scalar `a` with `ψ (x u) = a ψ u` for all `u` form a subalgebra of `B`, and so do those with
`ψ (u x) = a ψ u` for all `u`. In other words, `ψ` is an eigenvector of the operators
`ψ ↦ ψ (x ·)`, respectively `ψ ↦ ψ (· x)`. To check that a linear map is multiplicative up to
scalars on a subalgebra, it is therefore enough to check generators.

## Main definitions

* `TauCeti.leftEigenSubalgebra`: the `x` with `ψ (x u) = a ψ u` for a scalar `a`.
* `TauCeti.rightEigenSubalgebra`: the `x` with `ψ (u x) = a ψ u` for a scalar `a`.
-/

public section

namespace TauCeti

variable {S B N : Type*} [CommSemiring S] [Semiring B] [Algebra S B] [AddCommMonoid N] [Module S N]

/-- The subalgebra of the elements `x` of an `S`-algebra for which `ψ (x u)` is a multiple of `ψ u`
by a scalar of `S` independent of `u`, for an `S`-linear map `ψ`. -/
def leftEigenSubalgebra (ψ : B →ₗ[S] N) : Subalgebra S B where
  carrier := {x | ∃ a : S, ∀ u, ψ (x * u) = a • ψ u}
  algebraMap_mem' a := ⟨a, fun u => by rw [← Algebra.smul_def, map_smul]⟩
  add_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, fun u => by rw [add_mul, map_add, ha, hb, add_smul]⟩
  mul_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a * b, fun u => by rw [mul_assoc, ha, hb, mul_smul]⟩

/-- The subalgebra of the elements `x` of an `S`-algebra for which `ψ (u x)` is a multiple of `ψ u`
by a scalar of `S` independent of `u`, for an `S`-linear map `ψ`. -/
def rightEigenSubalgebra (ψ : B →ₗ[S] N) : Subalgebra S B where
  carrier := {x | ∃ a : S, ∀ u, ψ (u * x) = a • ψ u}
  algebraMap_mem' a := ⟨a, fun u => by rw [← Algebra.commutes, ← Algebra.smul_def, map_smul]⟩
  add_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, fun u => by rw [mul_add, map_add, ha, hb, add_smul]⟩
  mul_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨b * a, fun u => by rw [← mul_assoc, hb, ha, mul_smul]⟩

theorem mem_leftEigenSubalgebra_iff {ψ : B →ₗ[S] N} {x : B} :
    x ∈ leftEigenSubalgebra ψ ↔ ∃ a : S, ∀ u, ψ (x * u) = a • ψ u :=
  (Iff.rfl)

theorem mem_rightEigenSubalgebra_iff {ψ : B →ₗ[S] N} {x : B} :
    x ∈ rightEigenSubalgebra ψ ↔ ∃ a : S, ∀ u, ψ (u * x) = a • ψ u :=
  (Iff.rfl)

end TauCeti
