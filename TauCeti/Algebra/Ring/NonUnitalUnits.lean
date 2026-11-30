/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.Algebra.Ring.Hom.Defs

import Mathlib.Tactic.NoncommRing

/-!
# Induced homomorphism of unit groups along a non-unital ring homomorphism

A non-unital ring homomorphism `f : K →ₙ+* R` between unital rings `K` and `R` need not send `1`
to `1`, so it does not directly restrict to a homomorphism `Kˣ →* Rˣ`. However, the map
`x ↦ 1 + f (x - 1)` is a multiplicative monoid homomorphism `K →* R` (the identity on `1` and
respecting multiplication via `(1 + f a)(1 + f b) = 1 + f (a + b + a b)` for `a = x - 1`,
`b = y - 1`), and therefore induces a group homomorphism `NonUnitalRingHom.unitsMap f : Kˣ →* Rˣ`.
When `f` is unital, this agrees with `Units.map f.toMonoidHom`.

## Main definitions

* `NonUnitalRingHom.unitsMap`: the group homomorphism `Kˣ →* Rˣ` sending `u ↦ 1 + f (u - 1)`.

## Main results

* `NonUnitalRingHom.val_unitsMap`: `((f.unitsMap u : Rˣ) : R) = 1 + f ((u : K) - 1)`.
* `NonUnitalRingHom.unitsMap_id`: `(NonUnitalRingHom.id K).unitsMap = MonoidHom.id Kˣ`.
* `NonUnitalRingHom.unitsMap_comp`: `(g.comp f).unitsMap = g.unitsMap.comp f.unitsMap`.
* `NonUnitalRingHom.unitsMap_toNonUnitalRingHom`: for a unital `f : K →+* R`,
  `f.toNonUnitalRingHom.unitsMap = Units.map f.toMonoidHom`.
* `NonUnitalRingHom.unitsMap_injective`: if `f` is injective, then `f.unitsMap` is injective.

## Provenance

`NonUnitalRingHom.unitsMap` is adapted from `New.unitsMapNonUnital` in
`grh/src/Lib/General/Measure/HaarModulus.lean`
(https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/General/Measure/HaarModulus.lean)
of `grh-lean` (Apache 2.0, Copyright 2026 Anthropic, PBC), paired with its functoriality, unital
compatibility, and injectivity lemmas.
-/

public section

namespace NonUnitalRingHom

variable {K R S : Type*} [Ring K] [Ring R] [Ring S]

/-- For a non-unital ring homomorphism `f : K →ₙ+* R` between rings, the induced group homomorphism
`Kˣ →* Rˣ` sending `u` to `1 + f (u - 1)`. -/
def unitsMap (f : K →ₙ+* R) : Kˣ →* Rˣ :=
  Units.map
    { toFun x := 1 + f (x - 1)
      map_one' := by simp
      map_mul' x y := by
        have h : x * y - 1 = (x - 1) + (y - 1) + (x - 1) * (y - 1) := by noncomm_ring
        rw [h, map_add, map_add, map_mul]
        noncomm_ring }

@[simp]
theorem val_unitsMap (f : K →ₙ+* R) (u : Kˣ) :
    ((f.unitsMap u : Rˣ) : R) = 1 + f ((u : K) - 1) := by
  rw [unitsMap]
  rfl

@[simp]
theorem unitsMap_id : (NonUnitalRingHom.id K).unitsMap = MonoidHom.id Kˣ := by
  ext u
  simp

theorem unitsMap_comp (g : R →ₙ+* S) (f : K →ₙ+* R) :
    (g.comp f).unitsMap = g.unitsMap.comp f.unitsMap := by
  ext u
  simp

@[simp]
theorem unitsMap_toNonUnitalRingHom (f : K →+* R) :
    f.toNonUnitalRingHom.unitsMap = Units.map f.toMonoidHom := by
  ext u
  rw [val_unitsMap, Units.coe_map]
  change 1 + f ((u : K) - 1) = f u
  rw [map_sub, map_one, add_sub_cancel]

theorem unitsMap_injective {f : K →ₙ+* R} (hf : Function.Injective f) :
    Function.Injective f.unitsMap := by
  intro u v huv
  have hval := congrArg Units.val huv
  simp only [val_unitsMap, add_right_inj] at hval
  exact Units.ext (sub_left_inj.mp (hf hval))

end NonUnitalRingHom
