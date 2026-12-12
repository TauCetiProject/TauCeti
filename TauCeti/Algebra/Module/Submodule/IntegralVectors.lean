/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.Module.Submodule.Equiv

/-!
# Vectors with coordinates in the image of the scalar semiring

A family of linear tests with values in an algebra cuts out the submodule of vectors whose test
values lie in the image of the scalar semiring. The tests need not be independent, so one can use
all coordinates of several maps at once. For tests scaled by cancellable integral scalars,
`Submodule.mem_integralVectors_iff_dvd` recovers the original submodule by imposing divisibility
on the scaled coordinates.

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

namespace Submodule

variable {K V S : Type*} [CommSemiring K] [SetLike S K] [SubsemiringClass S K]
  [AddCommMonoid V] {I : Sort*} (O : S) [Module O V]

/-- The `i`th test evaluated on the integral vectors, with values in `O`. -/
noncomputable def integralVectorsCoord (t : I → V →ₗ[O] K) (i : I) :
    integralVectors O t →ₗ[O] O :=
  LinearMap.codRestrictOfInjective ((t i).comp (integralVectors O t).subtype)
    (Algebra.linearMap O K)
    (by simpa only [Algebra.coe_linearMap, Algebra.coe_algebraMap_ofSubsemiring] using
        (Subtype.val_injective : Function.Injective (Subtype.val : O → K))) fun x ↦ by
      simpa only [LinearMap.mem_range, ← Set.mem_range, Algebra.linearMap_apply,
        LinearMap.comp_apply, subtype_apply] using (mem_integralVectors_iff O t).mp x.property i

/-- Coercing an integral coordinate to `K` recovers the original test value. -/
@[simp] theorem coe_integralVectorsCoord (t : I → V →ₗ[O] K) (i : I) (x : integralVectors O t) :
    (integralVectorsCoord O t i x : K) = t i (x : V) := by
  rw [← Algebra.coe_algebraMap_ofSubsemiring O, ← Algebra.linearMap_apply, integralVectorsCoord,
    LinearMap.codRestrictOfInjective_comp_apply, LinearMap.comp_apply, subtype_apply]

/-- For a vector integral against tests scaled by cancellable scalars `q i`, integrality against
the original tests is equivalent to divisibility of each scaled coordinate by `q i` in `O`. -/
theorem mem_integralVectors_iff_dvd (t : I → V →ₗ[O] K) (q : I → O)
    (hq : ∀ i, IsLeftRegular (q i : K))
    (x : integralVectors O (fun i ↦ (q i : K) • t i)) :
    (x : V) ∈ integralVectors O t ↔
      ∀ i, q i ∣ integralVectorsCoord O (fun i ↦ (q i : K) • t i) i x := by
  rw [SubsemiringClass.mem_integralVectors_iff]
  refine forall_congr' fun i ↦ ?_
  simp only [dvd_def, ← Subtype.coe_inj, coe_integralVectorsCoord, LinearMap.smul_apply,
    smul_eq_mul, MulMemClass.coe_mul]
  exact ⟨fun h ↦ ⟨⟨_, h⟩, rfl⟩, fun ⟨c, hc⟩ ↦ (hq i hc).symm ▸ c.property⟩

end Submodule
