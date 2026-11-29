/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZMod
public import TauCeti.Algebra.Category.FilteredFrobeniusModule.Basic

/-!
# `ZMod p`-module structure on morphisms into a `p`-torsion filtered Frobenius module

When the target `N` of morphisms `M ⟶ N` in `TauCeti.FilteredFrobeniusModule σ ϖ` is killed by
`p : ℕ`, the additive group `M ⟶ N` is killed by `p` and therefore carries a canonical
`ZMod p`-module structure (`TauCeti.FilteredFrobeniusModule.zmodModuleHom`).

## Main definitions

* `TauCeti.FilteredFrobeniusModule.zmodModuleHom`: the `ZMod p`-module structure on `M ⟶ N` when
  `N` is killed by `p`.

## Main results

* `TauCeti.FilteredFrobeniusModule.nsmul_hom_eq_zero`: every morphism into a `p`-torsion object is
  killed by `p`.
-/

public section

open CategoryTheory

namespace TauCeti.FilteredFrobeniusModule

variable {W : Type*} [CommRing W] {σ : W →+* W} {ϖ : W}

/-- If `N` is killed by `p : ℕ`, then every morphism `M ⟶ N` is killed by `p`. -/
theorem nsmul_hom_eq_zero {p : ℕ} {M N : FilteredFrobeniusModule σ ϖ}
    (hN : ∀ y : N, p • y = 0) (f : M ⟶ N) : p • f = 0 := by
  ext x
  rw [hom_nsmul, LinearMap.smul_apply, hom_zero, LinearMap.zero_apply]
  exact hN (f x)

/-- Morphisms into a filtered Frobenius module killed by `p` form a `ZMod p`-module. -/
@[expose, instance_reducible]
noncomputable def zmodModuleHom {p : ℕ} (M N : FilteredFrobeniusModule σ ϖ)
    (hN : ∀ y : N, p • y = 0) : Module (ZMod p) (M ⟶ N) :=
  AddCommGroup.zmodModule (nsmul_hom_eq_zero hN)

end TauCeti.FilteredFrobeniusModule
