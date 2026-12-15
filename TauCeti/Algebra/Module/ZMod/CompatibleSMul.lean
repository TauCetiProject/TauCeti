/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZMod

/-!
# Linear maps between `ℤ/nℤ`-modules commute with the `ℤ/nℤ`-scalars

Every additive map between `ZMod n`-modules is `ZMod n`-linear (`ZMod.map_smul`). So a map
between `ZMod n`-modules that is linear over any semiring `S` commutes with the `ZMod n`-scalars,
which is Mathlib's `LinearMap.CompatibleSMul M M₂ (ZMod n) S`. This is the `ZMod n` counterpart of
Mathlib's `LinearMap.CompatibleSMul.intModule`, and it lets `LinearMap.restrictScalars` and
`LinearEquiv.restrictScalars` turn a `ℤ`-linear map between `ZMod n`-modules into a `ZMod n`-linear
one.

## Main results

* `LinearMap.CompatibleSMul.zmodModule`: the instance `LinearMap.CompatibleSMul M M₂ (ZMod n) S`.
-/

public section

/-- A map between `ZMod n`-modules that is linear over a semiring `S` commutes with the
`ZMod n`-scalars, since it is additive. -/
instance LinearMap.CompatibleSMul.zmodModule {n : ℕ} {M M₂ S : Type*} [AddCommMonoid M]
    [AddCommMonoid M₂] [Module (ZMod n) M] [Module (ZMod n) M₂] [Semiring S] [Module S M]
    [Module S M₂] : LinearMap.CompatibleSMul M M₂ (ZMod n) S :=
  ⟨fun f c x ↦ by
    -- a `ZMod n`-module is an additive group, which `ZMod.map_smul` needs
    let _ : AddCommGroup M := Module.addCommMonoidToAddCommGroup (ZMod n)
    let _ : AddCommGroup M₂ := Module.addCommMonoidToAddCommGroup (ZMod n)
    exact ZMod.map_smul f c x⟩
