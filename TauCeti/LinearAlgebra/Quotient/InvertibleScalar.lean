/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.LinearAlgebra.Quotient.Defs
import TauCeti.RingTheory.Regular.IsSMulRegular

/-!
# Invertible scalars on cokernels

If a scalar `r` acts surjectively on a module `M` and invertibly on `N`, it acts invertibly on the
cokernel `N ⧸ f(M)` of any linear map `f : M → N`: multiplication by `r` is surjective on the
quotient because it is on `N`, and injective because `f(M)` is `r`-divisible, as `r` is surjective
on `M` (`IsSMulRegular.quotient_of_le_smul`). Multiplying `f` itself by an invertible scalar does
not change its range, hence not its cokernel.

## Main results

* `LinearMap.isUnit_algebraMap_end_quotient_range`: `r` acts invertibly on `N ⧸ f(M)`.
* `LinearMap.range_smul_of_isUnit`: `u • f` and `f` have the same range for a unit `u`.
-/

public section

open scoped Pointwise

/-- Multiplying a linear map by an invertible scalar does not change its range. Over a semifield,
this is `LinearMap.range_smul`. -/
theorem LinearMap.range_smul_of_isUnit {R R₂ M M₂ : Type*} [Semiring R] [CommSemiring R₂]
    [AddCommMonoid M] [AddCommMonoid M₂] [Module R M] [Module R₂ M₂] {σ : R →+* R₂}
    [RingHomSurjective σ] (f : M →ₛₗ[σ] M₂) {u : R₂} (hu : IsUnit u) :
    LinearMap.range (u • f) = LinearMap.range f := by
  obtain ⟨u, rfl⟩ := hu
  refine le_antisymm (LinearMap.range_smul_le_range f _) ?_
  simpa [smul_smul] using LinearMap.range_smul_le_range ((u : R₂) • f) (↑u⁻¹ : R₂)

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {r : R}

/-- If `r` acts surjectively on `M` and invertibly on `N`, then it acts invertibly on the cokernel
`N ⧸ f(M)` of an `R`-linear map `f : M →ₗ[R] N`. -/
theorem LinearMap.isUnit_algebraMap_end_quotient_range {N : Type*} [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (hM : Function.Surjective fun m : M ↦ r • m)
    (hN : IsUnit (algebraMap R (Module.End R N) r)) :
    IsUnit (algebraMap R (Module.End R (N ⧸ LinearMap.range f)) r) := by
  have hNr := (Module.End.isUnit_iff _).1 hN
  -- `f(M)` is `r`-divisible, as `r` is surjective on `M`.
  refine (Module.End.isUnit_iff _).2 ⟨IsSMulRegular.quotient_of_le_smul hNr.1 ?_, fun x ↦ ?_⟩
  · rintro _ ⟨m, rfl⟩
    obtain ⟨m', rfl⟩ := hM m
    beta_reduce
    rw [LinearMap.map_smul]
    exact Submodule.smul_mem_pointwise_smul _ _ _ ⟨m', rfl⟩
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨z, hz⟩ := hNr.2 y
    refine ⟨Submodule.Quotient.mk z, ?_⟩
    rw [Module.algebraMap_end_apply, ← Submodule.Quotient.mk_smul]
    exact congrArg _ hz

