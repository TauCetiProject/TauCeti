/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.RingHoms
public import TauCeti.NumberTheory.Padics.UnitsCharacter.Basic

/-!
# Mod-`p` cyclotomic character of `ℚ_pˣ`

This file constructs the mod-`p` cyclotomic character `ω : ℚ_[p]ˣ →ₜ* (ZMod p)ˣ`
(`TauCeti.padicModPCyclotomicCharacter p`), obtained by reducing `TauCeti.padicUnitPart p` modulo
`p`.

## Main definitions

* `TauCeti.padicModPCyclotomicCharacter`: the mod-`p` cyclotomic character `ω`.

## Main results

* `TauCeti.padicModPCyclotomicCharacter_eq`: `padicModPCyclotomicCharacter p` is the mod-`p`
  reduction of `padicUnitPart p`.

## References

* P. Colmez, *Représentations de GL₂(ℚ_p) et (φ, Γ)-modules*, Astérisque 330 (2010),
  Introduction §1.
* P. Colmez, *Représentations triangulines de dimension 2*, Astérisque 319 (2008), §0.1.
* P. Colmez, G. Dospinescu, V. Paškūnas, *The p-adic local Langlands correspondence for GL₂(ℚ_p)*,
  Camb. J. Math. 2 (2014), §1.1.
-/

public section

noncomputable section

namespace TauCeti

section CanonicalCharacters

variable (p : ℕ) [Fact p.Prime]

/-- **The mod-`p` cyclotomic character `ω : ℚ_[p]ˣ →ₜ* (ZMod p)ˣ`**, obtained by reducing
`TauCeti.padicUnitPart p` modulo `p`. -/
def padicModPCyclotomicCharacter : PadicUnitsCharacter p (ZMod p) :=
  PadicInt.unitsToZMod.comp (padicUnitPart p)

/-- `padicModPCyclotomicCharacter p` is the mod-`p` reduction of `padicUnitPart p`. -/
theorem padicModPCyclotomicCharacter_eq :
    padicModPCyclotomicCharacter p = PadicInt.unitsToZMod.comp (padicUnitPart p) :=
  (rfl)

/-- `ω(p) = 1`. -/
@[simp]
theorem padicModPCyclotomicCharacter_padicPrimeUnit :
    padicModPCyclotomicCharacter p (padicPrimeUnit p) = 1 := by
  rw [padicModPCyclotomicCharacter_eq]
  simp

/-- The value of `ω` in `ZMod p` is the mod-`p` reduction of `padicUnitPart p`. -/
@[simp]
theorem coe_padicModPCyclotomicCharacter_apply (x : ℚ_[p]ˣ) :
    (padicModPCyclotomicCharacter p x : ZMod p) = PadicInt.toZMod (padicUnitPart p x : ℤ_[p]) := by
  rw [padicModPCyclotomicCharacter_eq, ContinuousMonoidHom.coe_comp, Function.comp_apply,
    PadicInt.coe_unitsToZMod_apply]

/-- On `u ∈ ℤ_[p]ˣ`, `ω(u) = u mod p`. -/
theorem coe_padicModPCyclotomicCharacter_padicIntUnitsInclusion (u : ℤ_[p]ˣ) :
    (padicModPCyclotomicCharacter p (padicIntUnitsInclusion p u) : ZMod p) =
      PadicInt.toZMod (u : ℤ_[p]) := by
  rw [coe_padicModPCyclotomicCharacter_apply, padicUnitPart_padicIntUnitsInclusion]

end CanonicalCharacters

end TauCeti
