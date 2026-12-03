/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
import TauCeti.Algebra.Module.Torsion.Basic

/-!
# Torsion along injective linear maps

An injective linear map `f : M → N` reflects torsion: if `a • f x = 0` for a nonzerodivisor `a`,
then `f (a • x) = 0`, so `a • x = 0`. Hence an element of `M` is torsion exactly when its image is
(`LinearMap.comap_torsion_of_injective`). If moreover every torsion element of `N` lies in the
range of `f`, then `f` maps the torsion submodule of `M` onto that of `N`
(`LinearMap.map_torsion_of_injective`) and restricts to an isomorphism of torsion submodules
(`LinearMap.torsionEquivOfInjective`).

This computes the torsion of a module from a submodule that contains all of it, for instance the
torsion of the homology of a mapping torus from the image of the homology of its fibre.

## Main definitions

* `LinearMap.torsionEquivOfInjective`: the isomorphism `torsion R M ≃ₗ[R] torsion R N` induced by
  an injective linear map whose range contains the torsion of `N`.

## Main results

* `LinearMap.comap_torsion_of_injective`: an injective linear map reflects torsion.
* `LinearMap.map_torsion_of_injective`: it maps the torsion of `M` onto the torsion of `N` when its
  range contains the latter.
-/

public section

open Function Submodule

namespace LinearMap

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] {f : M →ₗ[R] N}

/-- An injective linear map reflects torsion: `x` is a torsion element exactly when `f x` is. -/
theorem comap_torsion_of_injective (hf : Injective f) :
    (torsion R N).comap f = torsion R M := by
  refine le_antisymm (fun x hx ↦ ?_) f.le_comap_torsion
  obtain ⟨a, ha⟩ := (mem_torsion_iff _).mp (mem_comap.mp hx)
  exact (mem_torsion_iff x).mpr ⟨a, hf (by rw [LinearMap.map_smul_of_tower, ha, map_zero])⟩

/-- An injective linear map whose range contains every torsion element of `N` maps the torsion
submodule of `M` onto the torsion submodule of `N`. -/
theorem map_torsion_of_injective (hf : Injective f) (h : torsion R N ≤ range f) :
    (torsion R M).map f = torsion R N := by
  rw [← comap_torsion_of_injective hf, map_comap_eq_self h]

/-- **The torsion of a module from a submodule containing it.** An injective linear map `f` whose
range contains every torsion element of `N` restricts to an isomorphism from the torsion submodule
of `M` onto the torsion submodule of `N`. -/
noncomputable def torsionEquivOfInjective (f : M →ₗ[R] N) (hf : Injective f)
    (h : torsion R N ≤ range f) : torsion R M ≃ₗ[R] torsion R N :=
  (equivMapOfInjective f hf (torsion R M)).trans
    (LinearEquiv.ofEq _ _ (map_torsion_of_injective hf h))

/-- The isomorphism `LinearMap.torsionEquivOfInjective` is `f` on torsion elements. -/
@[simp]
theorem coe_torsionEquivOfInjective_apply (hf : Injective f) (h : torsion R N ≤ range f)
    (x : torsion R M) : (f.torsionEquivOfInjective hf h x : N) = f x :=
  (rfl)

end LinearMap
