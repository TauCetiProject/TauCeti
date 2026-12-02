/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import TauCeti.RingTheory.KrullSchmidt.Existence

/-!
# Indecomposable integral group lattices

`TauCeti.exists_isInternal_isIndecomposableModule_of_finite_of_isTorsionFree` applies
`TauCeti.exists_isInternal_isIndecomposableModule_of_isNoetherian` to an integral lattice
over a monoid ring, retaining freeness and finiteness over `ℤ` on each summand.
-/

public section

open Module

namespace TauCeti

/-- A `ℤ[G]`-module that is finite and torsion-free over `ℤ` is the internal direct sum of
finitely many indecomposable `ℤ[G]`-submodules that are finite and free over `ℤ`.
`DirectSum.IsInternal` says that the canonical map from this direct sum is a linear
isomorphism. The monoid `G` need not be finite, and the sum may be empty. -/
theorem exists_isInternal_isIndecomposableModule_of_finite_of_isTorsionFree
    {G L : Type*} [Monoid G] [AddCommGroup L] [Module (MonoidAlgebra ℤ G) L]
    [Module.Finite ℤ L] [IsTorsionFree ℤ L] :
    ∃ s : Finset (Submodule (MonoidAlgebra ℤ G) L),
      (∀ N : s, IsIndecomposableModule (MonoidAlgebra ℤ G) N.val ∧
        Module.Finite ℤ ↥N.val ∧ Module.Free ℤ ↥N.val) ∧
      DirectSum.IsInternal fun N : s ↦ N.val := by
  classical
  have hZ : IsNoetherian ℤ L := inferInstance
  have hRG : IsNoetherian (MonoidAlgebra ℤ G) L := isNoetherian_of_tower ℤ hZ
  obtain ⟨s, hs, hInternal⟩ :=
    exists_isInternal_isIndecomposableModule_of_isNoetherian (A := MonoidAlgebra ℤ G) (M := L)
  have hLattice (N : s) : Module.Finite ℤ ↥N.val ∧ Module.Free ℤ ↥N.val := by
    let f : ↥N.val →ₗ[ℤ] L := N.val.subtype.restrictScalars ℤ
    have hf : Function.Injective f := N.val.subtype_injective
    have : Module.Finite ℤ ↥N.val := Module.Finite.of_injective f hf
    have : IsTorsionFree ℤ ↥N.val := Function.Injective.moduleIsTorsionFree f hf f.map_smul
    exact ⟨inferInstance, inferInstance⟩
  exact ⟨s, fun N ↦ ⟨hs N N.property, hLattice N⟩, hInternal⟩

end TauCeti
