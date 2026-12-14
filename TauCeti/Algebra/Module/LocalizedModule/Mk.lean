/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.Algebra.Module.Submodule.Pointwise

/-!
# Division by a fixed denominator in a localized module

For a localization map `f : M → M'` at a submonoid `S` of `R` and a fixed `s ∈ S`, the fraction
`IsLocalizedModule.mk' f m s = f m / s` is `R`-linear in `m`.

## Main definitions

* `IsLocalizedModule.mk'LinearMap f s`: the `R`-linear map `m ↦ f m / s`.

## Main results

* `IsLocalizedModule.coe_comap_mk'LinearMap`: the preimage of `N` under `m ↦ f m / s` is the set
  of `m` with `f m / s ∈ N`.
* `IsLocalizedModule.mk'_mem_smul_submodule_iff`: for `t ∈ S`, the fraction `f m / s` lies in
  `t • N` exactly when `f m / (s * t)` lies in `N`.
-/

public section

open Pointwise

namespace IsLocalizedModule

variable {R M M' : Type*} [CommSemiring R] {S : Submonoid R} [AddCommMonoid M] [Module R M]
  [AddCommMonoid M'] [Module R M'] (f : M →ₗ[R] M') [IsLocalizedModule S f]

/-- For a fixed `s ∈ S`, the `R`-linear map `m ↦ f m / s`. -/
@[expose] noncomputable def mk'LinearMap (s : S) : M →ₗ[R] M' where
  toFun m := mk' f m s
  map_add' a b := mk'_add f a b s
  map_smul' r m := mk'_smul f r m s

/-- `IsLocalizedModule.mk'LinearMap f s` sends `m` to `f m / s`. -/
@[simp]
theorem mk'LinearMap_apply (s : S) (m : M) : mk'LinearMap f s m = mk' f m s :=
  rfl

/-- The preimage of a submodule `N` under `m ↦ f m / s` is the set of `m` with `f m / s ∈ N`. -/
theorem coe_comap_mk'LinearMap (N : Submodule R M') (s : S) :
    (N.comap (mk'LinearMap f s) : Set M) = {m | mk' f m s ∈ N} := by
  ext m
  simp

/-- For `t ∈ S`, the fraction `f m / s` lies in `t • N` exactly when `f m / (s * t)` lies in
`N`. -/
theorem mk'_mem_smul_submodule_iff (N : Submodule R M') (m : M) (s t : S) :
    mk' f m s ∈ (t : R) • N ↔ mk' f m (s * t) ∈ N := by
  have key : (t : R) • mk' f m (s * t) = mk' f m s := by
    rw [← mk'_smul, ← Submonoid.smul_def, mk'_cancel_right]
  rw [← key, Submodule.mem_smul_pointwise_iff_exists]
  refine ⟨fun ⟨w, hw, h⟩ ↦ ?_, fun h ↦ ⟨_, h, rfl⟩⟩
  exact (smul_inj f t w _).1 h ▸ hw

end IsLocalizedModule
