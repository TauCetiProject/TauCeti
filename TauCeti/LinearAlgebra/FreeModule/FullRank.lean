/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Finiteness.Defs
import TauCeti.LinearAlgebra.Dimension.Localization

/-!
# Multiplication through a finite free submodule

A finite module over a domain admits a finite free submodule whose inclusion is invertible
up to a nonzero scalar. The two composite equations allow the same scalar to be used on
dual maps and on positive Ext groups, even for modules with torsion.
-/

public section

/-- Some nonzero multiple of the identity factors through a finite free submodule,
with the same scalar in the reverse composite. -/
theorem TauCeti.exists_finite_free_submodule_comp_eq_smul {R M : Type*} [CommRing R]
    [IsDomain R] [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ (F : Submodule R M) (f : M →ₗ[R] F) (a : R), Module.Free R F ∧ Module.Finite R F ∧
      a ≠ 0 ∧ F.subtype ∘ₗ f = a • LinearMap.id ∧ f ∘ₗ F.subtype = a • LinearMap.id := by
  obtain ⟨n, v, a, hv, ha, hmem, -⟩ :=
    TauCeti.exists_linearIndependent_smul_mem_span (A := R) (M := M)
  let F := Submodule.span R (Set.range v)
  have : Module.Free R F := Module.Free.of_basis (Module.Basis.span hv)
  have : Module.Finite R F := Module.Finite.of_basis (Module.Basis.span hv)
  let f : M →ₗ[R] F := (a • LinearMap.id).codRestrict F hmem
  refine ⟨F, f, a, inferInstance, inferInstance, ha, ?_, ?_⟩ <;> ext <;> simp [f]
