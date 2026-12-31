/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Local.Conductor.Basic
public import TauCeti.NumberTheory.DirichletCharacter.Conductor
public import TauCeti.NumberTheory.Padics.UnitFiltration
public import TauCeti.NumberTheory.Padics.UnitsCharacter
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.NumberTheory.MulChar.Injective

/-!
# Local conductors of Dirichlet characters of prime-power level

Extend a Dirichlet character modulo `p ^ n` to `ℚ_[p]ˣ` by evaluating it on the unit part.
This normalization sends `p` to `1` and uses the character itself on integral units.
The local conductor exponent is exactly the exponent of `p` in the Dirichlet conductor,
even when the given modulus is larger than the conductor.

The comparison uses `TauCeti.map_unitsPrincipal_eq_unitFiltration` at every depth, including
zero. In particular a faithful complex character of the residue units has conductor exponent
one for odd `p`, despite being trivial on the principal units. We use the Teichmüller lift
construction of `MulChar.exists_injective_of_isAlgebraic` for this example.
-/

public section

open TauCeti TauCeti.ClassFieldTheory

namespace DirichletCharacter

variable {p n : ℕ} [hp : Fact p.Prime]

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

end

variable (χ : DirichletCharacter ℂ (p ^ n))

/-- At every depth up to the given exponent, local triviality is exactly descent of the
Dirichlet character to that level. -/
theorem characterConductorExp_padicCharacter_le_iff {m : ℕ} (hm : m ≤ n) :
    characterConductorExp ℚ_[p] χ.padicCharacter ≤ m ↔ χ.FactorsThrough (p ^ m) := by
  rw [characterConductorExp_le_iff, ← map_unitsPrincipal_eq_unitFiltration,
    factorsThrough_iff_ker_unitsMap (pow_dvd_pow p hm)]
  have hinc (u : ℤ_[p]ˣ) :
      Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom u = padicIntUnitsInclusion p u :=
    Units.ext (coe_padicIntUnitsInclusion_apply u).symm
  constructor
  · intro h a ha
    obtain ⟨u, rfl⟩ := PadicInt.unitsToZModPow_surjective n a
    rw [MonoidHom.mem_ker, PadicInt.unitsMap_unitsToZModPow, unitsToZModPow_eq_one_iff] at ha
    rw [MonoidHom.mem_ker, ← padicCharacter_padicIntUnitsInclusion]
    exact h (Subgroup.mem_map.mpr ⟨u, ha, hinc u⟩)
  · rintro h _ ⟨u, hu, rfl⟩
    rw [MonoidHom.mem_ker, hinc]
    refine (χ.padicCharacter_padicIntUnitsInclusion u).trans (h ?_)
    rwa [MonoidHom.mem_ker, PadicInt.unitsMap_unitsToZModPow, unitsToZModPow_eq_one_iff]

/-- Raising `p` to the local conductor exponent recovers the Dirichlet conductor. -/
@[simp]
theorem pow_characterConductorExp_padicCharacter :
    p ^ characterConductorExp ℚ_[p] χ.padicCharacter = χ.conductor := by
  obtain ⟨m, hm, he⟩ := (Nat.dvd_prime_pow hp.out).mp χ.conductor_dvd_level
  have hle := (χ.characterConductorExp_padicCharacter_le_iff hm).mpr
    (he ▸ χ.factorsThrough_conductor)
  apply Nat.dvd_antisymm
  · rw [he]
    exact pow_dvd_pow p hle
  · exact χ.conductor_dvd_of_mem_conductorSet
      ((χ.characterConductorExp_padicCharacter_le_iff (hle.trans hm)).mp le_rfl)

variable {χ} in
/-- A primitive character modulo `p ^ n` gives a local character of conductor exponent `n`. -/
theorem IsPrimitive.characterConductorExp_padicCharacter (hχ : χ.IsPrimitive) :
    characterConductorExp ℚ_[p] χ.padicCharacter = n :=
  (pow_right_strictMono₀ hp.out.one_lt).injective
    (χ.pow_characterConductorExp_padicCharacter.trans ((isPrimitive_def _).mp hχ))

/-- For odd `p` there is a complex realization of the Teichmüller character, faithful on
residue units. Its local extension has conductor exponent one and kills exactly the principal
units among integral units. -/
theorem exists_injective_and_characterConductorExp_padicCharacter_eq_one (hp₂ : 2 < p) :
    ∃ χ : DirichletCharacter ℂ (p ^ 1), Function.Injective χ ∧
      characterConductorExp ℚ_[p] χ.padicCharacter = 1 ∧
      ∀ u : ℤ_[p]ˣ, χ.padicCharacter (padicIntUnitsInclusion p u) = 1 ↔
        u ∈ unitsPrincipal p 1 := by
  have hprime : (p ^ 1).Prime := by simpa using hp.out
  have : Fact (p ^ 1).Prime := ⟨hprime⟩
  obtain ⟨ψ, hψ⟩ := MulChar.exists_injective_of_isAlgebraic (ZMod (p ^ 1)) (ZMod (p ^ 1)) ℂ
  let χ : DirichletCharacter ℂ (p ^ 1) := ψ
  have hker (u : ℤ_[p]ˣ) :
      χ.padicCharacter (padicIntUnitsInclusion p u) = 1 ↔ u ∈ unitsPrincipal p 1 := by
    rw [padicCharacter_padicIntUnitsInclusion, ← unitsToZModPow_eq_one_iff,
      Units.ext_iff, MulChar.coe_toUnitHom, Units.val_one, ← map_one χ, hψ.eq_iff,
      Units.val_eq_one]
  refine ⟨χ, hψ, IsPrimitive.characterConductorExp_padicCharacter
    (isPrimitive_of_ne_one_of_prime hprime ?_), hker⟩
  intro he
  apply neg_one_notMem_unitsPrincipal (p := p) (f := 1) (by simpa using hp₂)
  rw [← hker, he, padicCharacter_padicIntUnitsInclusion]
  rw [Units.ext_iff, MulChar.coe_toUnitHom, Units.val_one, MulChar.one_apply_coe]

end DirichletCharacter
