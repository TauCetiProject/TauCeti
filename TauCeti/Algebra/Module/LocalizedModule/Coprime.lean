/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Coprime.Basic

/-!
# Localization modulo a scalar coprime to the denominators

If a scalar kills the localized module and is coprime to every denominator, its
multiples form exactly the kernel of localization.
-/

public section

open scoped Pointwise

namespace IsLocalizedModule

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (S : Submonoid R) {t : R}

/-- If a scalar coprime to the denominators kills the target of a localization, its image
on the source is exactly the kernel. -/
theorem ker_eq_smul_top_of_isCoprime (g : M →ₗ[R] N) [IsLocalizedModule S g]
    (hc : ∀ s ∈ S, IsCoprime s t) (ht : ∀ y : N, t • y = 0) :
    LinearMap.ker g = t • (⊤ : Submodule R M) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨s, hs, he⟩ := (mem_ker_iff S).mp hx
    obtain ⟨a, b, hab⟩ := hc s hs
    rw [Submodule.mem_smul_pointwise_iff_exists]
    refine ⟨b • x, Submodule.mem_top, ?_⟩
    simpa only [add_smul, mul_smul, he, smul_zero, zero_add, one_smul,
      smul_comm t b x] using congrArg (fun r : R ↦ r • x) hab
  · intro x hx
    obtain ⟨y, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists ..).mp hx
    rw [LinearMap.mem_ker, map_smul, ht]

end IsLocalizedModule
