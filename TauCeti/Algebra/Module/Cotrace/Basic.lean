/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Module.Submodule.Range

/-!
# Cotraces of families of modules

The cotrace of a family in a module is the intersection of the kernels of all linear maps
from that module into members of the family. Linear maps preserve cotraces, and a linear map
takes values in a cotrace exactly when every composite with a map into the family vanishes.
-/

public section

namespace TauCeti.Module

variable (R : Type*) [Semiring R] {J : Type*} (E : J → Type*)
  [∀ j, AddCommMonoid (E j)] [∀ j, Module R (E j)]
  (M : Type*) [AddCommMonoid M] [Module R M]

/-- The intersection of the kernels of all linear maps from `M` to the family `E`. -/
def cotraceFamily : Submodule R M :=
  ⨅ (j : J) (f : M →ₗ[R] E j), LinearMap.ker f

/-- Express the cotrace as an infimum indexed by the family and the maps to each member. -/
theorem cotraceFamily_def :
    cotraceFamily R E M = ⨅ (j : J) (f : M →ₗ[R] E j), LinearMap.ker f :=
  (rfl)

/-- The cotrace is the greatest submodule lying in all kernels of maps into the family. -/
theorem le_cotraceFamily_iff (p : Submodule R M) :
    p ≤ cotraceFamily R E M ↔ ∀ j (f : M →ₗ[R] E j), p ≤ LinearMap.ker f := by
  simp only [cotraceFamily_def, le_iInf_iff]

/-- An element lies in the cotrace exactly when every map into the family kills it. -/
theorem mem_cotraceFamily_iff (x : M) :
    x ∈ cotraceFamily R E M ↔ ∀ j (f : M →ₗ[R] E j), f x = 0 := by
  simp only [cotraceFamily_def, Submodule.mem_iInf, LinearMap.mem_ker]

/-- Replacing each target by a linearly equivalent module preserves the cotrace. -/
theorem cotraceFamily_congr {E' : J → Type*}
    [∀ j, AddCommMonoid (E' j)] [∀ j, Module R (E' j)] (e : ∀ j, E j ≃ₗ[R] E' j) :
    cotraceFamily R E M = cotraceFamily R E' M := by
  rw [cotraceFamily_def, cotraceFamily_def]
  refine iInf_congr fun j ↦ Equiv.iInf_congr
    (LinearEquiv.arrowCongrAddEquiv (LinearEquiv.refl R M) (e j)).toEquiv fun f ↦ ?_
  exact (e j).ker_comp f

variable {M} {N : Type*} [AddCommMonoid N] [Module R N]

/-- A map takes values in the cotrace exactly when every composite into the family vanishes. -/
theorem range_le_cotraceFamily_iff (g : N →ₗ[R] M) :
    LinearMap.range g ≤ cotraceFamily R E M ↔ ∀ j (f : M →ₗ[R] E j), f.comp g = 0 := by
  simp only [le_cotraceFamily_iff, LinearMap.range_le_ker_iff]

/-- A linear map carries the cotrace of its source into the cotrace of its target. -/
theorem cotraceFamily_le_comap (g : M →ₗ[R] N) :
    cotraceFamily R E M ≤ (cotraceFamily R E N).comap g :=
  fun x hx ↦ (mem_cotraceFamily_iff R E N (g x)).2 fun j f ↦
    (mem_cotraceFamily_iff R E M x).1 hx j (f.comp g)

end TauCeti.Module
