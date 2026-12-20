/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Basic.Finite.Defs
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Data.SetLike.Fintype
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Basic submodule lemmas

Membership in a submodule splits into membership of the parts scaled by `r` and `1 - r`,
without requiring `r` to be idempotent. Over a finite semiring, a finite module has finitely many
submodules (`Submodule.finite_of_finite`), and conversely a module with finitely many submodules
is finite (`TauCeti.finite_of_finite_submodule`).
-/

public section

namespace Submodule

/-- A vector belongs to a submodule exactly when both complementary scalar parts do. -/
theorem mem_iff_smul_mem_and_one_sub_smul_mem {R M : Type*} [Ring R] [AddCommMonoid M]
    [Module R M] (L : Submodule R M) (r : R) {y : M} :
    y ∈ L ↔ r • y ∈ L ∧ (1 - r) • y ∈ L := by
  refine ⟨fun hy ↦ ⟨L.smul_mem r hy, L.smul_mem (1 - r) hy⟩, fun h ↦ ?_⟩
  simpa only [smul_add_one_sub_smul] using L.add_mem h.1 h.2

/-- A finite module over a finite semiring has finitely many submodules. -/
instance finite_of_finite {R M : Type*} [Semiring R] [Finite R] [AddCommMonoid M] [Module R M]
    [Module.Finite R M] : Finite (Submodule R M) :=
  have : Finite M := Module.finite_of_finite R
  inferInstance

end Submodule

namespace TauCeti

/-- A module with finitely many submodules over a finite semiring is finite. -/
theorem finite_of_finite_submodule {K V : Type*} [Semiring K] [Finite K]
    [AddCommMonoid V] [Module K V] [Finite (Submodule K V)] : Finite V := by
  have : IsNoetherian K V := isNoetherian_mk Finite.to_wellFoundedGT
  exact Module.finite_of_finite K

end TauCeti

/-- A linear equivalence identifies submodules over a smaller ring exactly when it and its
inverse preserve membership in the respective submodules. -/
theorem Submodule.map_restrictScalars_eq_iff {K R M N : Type*} [Semiring K] [Semiring R]
    [SMul R K] [AddCommMonoid M] [AddCommMonoid N] [Module K M] [Module K N]
    [Module R M] [Module R N] [IsScalarTower R K M] [IsScalarTower R K N]
    (e : M ≃ₗ[K] N) (L : Submodule R M) (L' : Submodule R N) :
    L.map (e.toLinearMap.restrictScalars R) = L' ↔
      (∀ v ∈ L, e v ∈ L') ∧ (∀ w ∈ L', e.symm w ∈ L) := by
  rw [le_antisymm_iff, Submodule.map_le_iff_le_comap]
  change _ ∧ L' ≤ L.map (e.restrictScalars R).toLinearMap ↔ _
  rw [Submodule.map_equiv_eq_comap_symm]
  rfl
