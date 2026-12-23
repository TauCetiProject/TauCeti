/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.NumberTheory.ClassFieldTheory.Local.NormCharacter.Complex
public import TauCeti.NumberTheory.ClassFieldTheory.Local.Conductor.Basic
/-! # The conductor of a norm character

For a finite separable extension of a nonarchimedean local field with norm index dividing
two, `characterConductorExp` of the complex norm character equals `conductorExponent`. -/
public section
namespace TauCeti.ClassFieldTheory
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L]
  [Algebra.IsSeparable K L] (h : (normGroup K L).index ∣ 2)
/-- For a finite separable extension of a nonarchimedean local field with norm index dividing
two, `characterConductorExp` of its complex norm character equals `conductorExponent`. -/
theorem characterConductorExp_complexNormCharacter :
    characterConductorExp K (complexNormCharacter K L h isOpen_normGroup) =
      conductorExponent K L :=
  characterConductorExp_eq_conductorExponent_of_ker_eq_normGroup K L _
    (ker_complexNormCharacter K L h isOpen_normGroup)
end TauCeti.ClassFieldTheory
