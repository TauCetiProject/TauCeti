/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import TauCeti.NumberTheory.Padics.RingHoms
public import TauCeti.NumberTheory.Padics.UnitsCharacter

/-!
# Local extensions of Dirichlet characters

A character modulo `p ^ n` extends to `ℚ_[p]ˣ` by reduction of the unit part.
This extension sends `p` to one and is unchanged by raising the prime-power level.
-/

public section

open TauCeti

namespace DirichletCharacter

variable {p n : ℕ} [Fact p.Prime]

/-- The character of `ℚ_[p]ˣ` obtained by reducing the unit part modulo `p ^ n`. -/
noncomputable def padicCharacter {R : Type*} [CommMonoidWithZero R] [TopologicalSpace R]
    (χ : DirichletCharacter R (p ^ n)) : ℚ_[p]ˣ →ₜ* Rˣ :=
  (⟨χ.toUnitHom, continuous_of_discreteTopology⟩ : (ZMod (p ^ n))ˣ →ₜ* Rˣ).comp
    ((PadicInt.unitsToZModPow n).comp (padicUnitPart p))

section

variable {R : Type*} [CommMonoidWithZero R] [TopologicalSpace R]
  (χ : DirichletCharacter R (p ^ n))

/-- Evaluation on the reduction of the unit part. -/
theorem padicCharacter_apply (x : ℚ_[p]ˣ) :
    χ.padicCharacter x = χ.toUnitHom (PadicInt.unitsToZModPow n (padicUnitPart p x)) :=
  (rfl)

@[simp]
theorem padicCharacter_padicPrimeUnit : χ.padicCharacter (padicPrimeUnit p) = 1 := by
  simp [padicCharacter_apply]

@[simp]
theorem padicCharacter_padicIntUnitsInclusion (u : ℤ_[p]ˣ) :
    χ.padicCharacter (padicIntUnitsInclusion p u) = χ.toUnitHom (PadicInt.unitsToZModPow n u) := by
  rw [padicCharacter_apply, padicUnitPart_padicIntUnitsInclusion]

/-- Raising the prime-power level leaves the local character unchanged. -/
@[simp]
theorem padicCharacter_changeLevel {m : ℕ} (h : p ^ n ∣ p ^ m) :
    (changeLevel h χ).padicCharacter = χ.padicCharacter := by
  ext x : 1
  rw [padicCharacter_apply, changeLevel_toUnitHom, MonoidHom.comp_apply,
    PadicInt.unitsMap_unitsToZModPow, padicCharacter_apply]

end

end DirichletCharacter
