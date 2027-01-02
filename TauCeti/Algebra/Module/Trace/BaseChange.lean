/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Trace.Basic
public import TauCeti.RingTheory.TensorProduct.CentralBaseChange.Submodule

/-!
# Family traces under central base change

For a family of left modules over an `R`-algebra, the image of its trace after extension
of scalars lies in the trace of the extended family. If the extension is flat and each
source is finitely presented, `TauCeti.CentralBaseChange.homEquiv` gives equality.
This allows one to identify quotients by traces after a change of coefficients.
-/

public section

open scoped TensorProduct

namespace TauCeti.CentralBaseChange

attribute [local instance low] module

variable {R : Type*} [CommRing R] (S : Type*) [CommRing S] [Algebra R S]
  {A : Type*} [Ring A] [Algebra R A]
  {ι : Type*} (P : ι → Type*) [∀ j, AddCommGroup (P j)]
  [∀ j, Module R (P j)] [∀ j, Module A (P j)] [∀ j, IsScalarTower R A (P j)]
  (M : Type*) [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]

/-- Every change of coefficients carries the family trace into the new trace. -/
theorem submodule_traceFamily_le :
    submodule (A := R) S (Module.traceFamily A P M) ≤
      Module.traceFamily (S ⊗[R] A) (fun j ↦ S ⊗[R] P j) (S ⊗[R] M) := by
  let T := Module.traceFamily (S ⊗[R] A) (fun j ↦ S ⊗[R] P j) (S ⊗[R] M)
  have h : Module.traceFamily A P M ≤ T.comap (includeRight R S A M) := by
    refine (Module.traceFamily_le_iff ..).2 ?_
    rintro j f _ ⟨x, rfl⟩
    rw [Submodule.mem_comap, includeRight_apply, ← map_tmul]
    exact Module.range_le_traceFamily _ _ _ j (map S f) ⟨_, rfl⟩
  rw [← Submodule.restrictScalars_le S, restrictScalars_submodule,
    Submodule.baseChange_le_iff_le_comap]
  intro x hx
  simpa only [Submodule.mem_comap, Submodule.restrictScalars_mem, includeRight_apply,
    TensorProduct.mk_apply] using h hx

/-- Flat central base change preserves the trace of any family of finitely presented
sources, with no finiteness hypothesis on the target. -/
theorem submodule_traceFamily [Module.Flat R S] [∀ j, Module.FinitePresentation A (P j)] :
    submodule (A := R) S (Module.traceFamily A P M) =
      Module.traceFamily (S ⊗[R] A) (fun j ↦ S ⊗[R] P j) (S ⊗[R] M) := by
  refine le_antisymm (submodule_traceFamily_le S P M) ?_
  let T := Module.traceFamily A P M
  have he := map_exact (A := R) S (LinearMap.exact_subtype_mkQ T) T.mkQ_surjective
  rw [submodule_def, ← he.linearMap_ker_eq, Module.traceFamily_le_ker_iff]
  intro j f
  obtain ⟨t, rfl⟩ := (homEquiv R S A (P j) M).surjective f
  have hz : LinearMap.compRight R (M := P j) T.mkQ = 0 := by
    refine LinearMap.ext fun g ↦ ?_
    rw [LinearMap.compRight_apply, LinearMap.zero_apply, ← LinearMap.range_le_ker_iff,
      Submodule.ker_mkQ]
    exact Module.range_le_traceFamily A P M j g
  rw [← homEquiv_lTensor_compRight, hz]
  simp

end TauCeti.CentralBaseChange
