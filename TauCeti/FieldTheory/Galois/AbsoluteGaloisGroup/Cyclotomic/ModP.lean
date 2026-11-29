/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
public import TauCeti.NumberTheory.Padics.RingHoms

/-!
# The mod-`p` cyclotomic character of an absolute Galois group

For a field `K` and a prime `p`, reducing the `p`-adic cyclotomic character
`continuousLocalCyclotomicCharacter p K : G_K →ₜ* ℤ_[p]ˣ` modulo `p` yields the continuous
mod-`p` cyclotomic character `modPLocalCyclotomicCharacter p K : G_K →ₜ* (ZMod p)ˣ`
(`TauCeti.modPLocalCyclotomicCharacter_eq`). Its values agree with reducing
`localCyclotomicCharacter p K` modulo `p` (`coe_modPLocalCyclotomicCharacter_apply`).

## Main definitions

* `TauCeti.modPLocalCyclotomicCharacter`: the mod-`p` cyclotomic character `G_K →ₜ* (ZMod p)ˣ`.

## Main results

* `TauCeti.modPLocalCyclotomicCharacter_eq`: `modPLocalCyclotomicCharacter p K` is the mod-`p`
  reduction of `continuousLocalCyclotomicCharacter p K`.
* `TauCeti.coe_modPLocalCyclotomicCharacter_apply`: `modPLocalCyclotomicCharacter p K σ` is the
  mod-`p` reduction of `localCyclotomicCharacter p K σ`.
-/

public section

noncomputable section

namespace TauCeti

variable (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]

/-- **The mod-`p` cyclotomic character** `G_K →ₜ* (ZMod p)ˣ`, defined as the mod-`p` reduction of
`continuousLocalCyclotomicCharacter p K`. -/
def modPLocalCyclotomicCharacter : Field.absoluteGaloisGroup K →ₜ* (ZMod p)ˣ :=
  PadicInt.unitsToZMod.comp (continuousLocalCyclotomicCharacter p K)

/-- `modPLocalCyclotomicCharacter p K` is the mod-`p` reduction of
`continuousLocalCyclotomicCharacter p K`. -/
theorem modPLocalCyclotomicCharacter_eq :
    modPLocalCyclotomicCharacter p K =
      PadicInt.unitsToZMod.comp (continuousLocalCyclotomicCharacter p K) :=
  (rfl)

/-- The value of `modPLocalCyclotomicCharacter p K` in `ZMod p` is the mod-`p` reduction of
`localCyclotomicCharacter p K`. -/
@[simp]
theorem coe_modPLocalCyclotomicCharacter_apply (σ : Field.absoluteGaloisGroup K) :
    (modPLocalCyclotomicCharacter p K σ : ZMod p) =
      PadicInt.toZMod (localCyclotomicCharacter p K σ : ℤ_[p]) := by
  rw [modPLocalCyclotomicCharacter_eq, ContinuousMonoidHom.coe_comp, Function.comp_apply,
    PadicInt.coe_unitsToZMod_apply, continuousLocalCyclotomicCharacter_apply]

end TauCeti
