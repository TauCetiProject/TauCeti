/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Module.Submodule.Range

/-!
# Vectors with coordinates in the image of the scalar semiring

A family of linear tests with values in an algebra cuts out the submodule of vectors whose test
values lie in the image of the scalar semiring. The tests need not be independent, so one can use
all coordinates of several maps at once.

## References

The intersection-of-pullbacks construction is adapted from `New.TwistedLattice.integralVectors`
in `grh/src/New/Reduction/Lattices/TwistedLattice.lean` of lsernau/grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, commit `72fead102f663d5c7a407964a13dc0cf9d977207`).
Here each test takes values in an algebra, with the image of the scalar semiring as the integrality
condition.
-/

public section

namespace Submodule

variable (A : Type*) {K V : Type*} [CommSemiring A] [Semiring K] [Algebra A K]
  [AddCommMonoid V] [Module A V] {I : Sort*}

/-- The submodule of vectors whose coordinates in the family `a` lie in the image of `A`. -/
def integralVectors (a : I → V →ₗ[A] K) : Submodule A V :=
  ⨅ i, (LinearMap.range (Algebra.linearMap A K)).comap (a i)

/-- The integral vectors form the intersection of the pullbacks of the scalar image
along the tests. -/
theorem integralVectors_def (a : I → V →ₗ[A] K) :
    integralVectors A a = ⨅ i, (LinearMap.range (Algebra.linearMap A K)).comap (a i) := (rfl)

/-- A submodule lies in the integral vectors exactly when every test maps it into the
scalar image. -/
@[simp] theorem le_integralVectors_iff (a : I → V →ₗ[A] K) {S : Submodule A V} :
    S ≤ integralVectors A a ↔ ∀ i, S ≤ (LinearMap.range (Algebra.linearMap A K)).comap (a i) := by
  rw [integralVectors_def, le_iInf_iff]

/-- A vector belongs to `integralVectors A a` exactly when each test value lies in the image
of the algebra map. -/
@[simp] theorem mem_integralVectors_iff (a : I → V →ₗ[A] K) {v : V} :
    v ∈ integralVectors A a ↔ ∀ i, a i v ∈ Set.range (algebraMap A K) := by
  simp only [integralVectors_def, mem_iInf, mem_comap, LinearMap.mem_range,
    Algebra.linearMap_apply, ← Set.mem_range]

/-- Pulling back the integral submodule amounts to composing each coordinate with the map. -/
@[simp] theorem comap_integralVectors {U : Type*} [AddCommMonoid U] [Module A U]
    (a : I → U →ₗ[A] K) (f : V →ₗ[A] U) :
    (integralVectors A a).comap f = integralVectors A (fun i ↦ (a i).comp f) := by
  ext v
  simp

/-- Testing all coordinates of all blocks at once cuts out the intersection of the integral
submodules for the individual blocks. -/
theorem integralVectors_sigma {J : Type*} {ι : J → Type*} (a : (j : J) → ι j → V →ₗ[A] K) :
    integralVectors A (fun i : Σ j, ι j ↦ a i.1 i.2) = ⨅ j, integralVectors A (a j) := by
  ext v
  simp [Sigma.forall]

end Submodule

/-- For scalars in a subsemiring, the test values must lie in the subsemiring itself. -/
@[simp high] theorem SubsemiringClass.mem_integralVectors_iff {C K V : Type*} [CommSemiring K]
    [SetLike C K] [SubsemiringClass C K] (A : C) [AddCommMonoid V] [Module A V] {I : Sort*}
    (a : I → V →ₗ[A] K) {v : V} : v ∈ Submodule.integralVectors A a ↔ ∀ i, a i v ∈ A := by
  simp only [Submodule.mem_integralVectors_iff, Algebra.coe_algebraMap_ofSubsemiring,
    Subtype.range_coe_subtype, Set.mem_ofPred_eq]
