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

If a scalar `r` acts invertibly on two modules `M` and `N`, it acts invertibly on the cokernel
`N ⧸ f(M)` of any linear map `f : M → N`: multiplication by `r` is surjective on the quotient
because it is on `N`, and injective because `f(M)` is `r`-divisible, as `r` is surjective on `M`
(`IsSMulRegular.quotient_of_le_smul`).

## Main results

* `LinearMap.isUnit_algebraMap_end_quotient_range`: `r` acts invertibly on `N ⧸ f(M)`.
-/

public section

open scoped Pointwise

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {r : R}

/-- If `r` acts invertibly on `M` and on `N`, then it acts invertibly on the cokernel `N ⧸ f(M)` of
an `R`-linear map `f : M →ₗ[R] N`. -/
theorem LinearMap.isUnit_algebraMap_end_quotient_range {N : Type*} [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (hM : IsUnit (algebraMap R (Module.End R M) r))
    (hN : IsUnit (algebraMap R (Module.End R N) r)) :
    IsUnit (algebraMap R (Module.End R (N ⧸ LinearMap.range f)) r) := by
  have hMr := (Module.End.isUnit_iff _).1 hM
  have hNr := (Module.End.isUnit_iff _).1 hN
  -- `f(M)` is `r`-divisible, as `r` is surjective on `M`.
  refine (Module.End.isUnit_iff _).2 ⟨IsSMulRegular.quotient_of_le_smul hNr.1 ?_, fun x ↦ ?_⟩
  · rintro _ ⟨m, rfl⟩
    obtain ⟨m', rfl⟩ := hMr.2 m
    rw [Module.algebraMap_end_apply, LinearMap.map_smul]
    exact Submodule.smul_mem_pointwise_smul _ _ _ ⟨m', rfl⟩
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨z, hz⟩ := hNr.2 y
    refine ⟨Submodule.Quotient.mk z, ?_⟩
    rw [Module.algebraMap_end_apply, ← Submodule.Quotient.mk_smul]
    exact congrArg _ hz

