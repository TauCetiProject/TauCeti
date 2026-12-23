/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.NumberTheory.ClassFieldTheory.Local.NormCharacter.Basic
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Units
/-! # Complex norm characters

The complex realization of a continuous norm sign preserves its kernel. -/
public noncomputable section
namespace TauCeti.ClassFieldTheory
variable (K : Type*) [CommRing K] [TopologicalSpace Kˣ] [ContinuousConstSMul Kˣ Kˣ]
  (L : Type*) [Ring L] [Algebra K L] (h : (normGroup K L).index ∣ 2)
  (ho : IsOpen (normGroup K L : Set Kˣ))
/-- For an open norm group of index dividing two, compose the sign with `Int.unitsCast`. -/
def complexNormCharacter : Kˣ →ₜ* ℂˣ :=
  (Int.unitsCast ℂ).comp (normCharacterContinuous K L h ho)
/-- The complex norm character takes the local sign into the complex units. -/
@[simp] theorem complexNormCharacter_apply (a : Kˣ) :
    complexNormCharacter K L h ho a = Int.unitsCast ℂ (normCharacter K L a) := by
  simp [complexNormCharacter, normCharacterContinuous]
/-- Realizing the sign in the complex units preserves the character kernel. -/
@[simp] theorem ker_complexNormCharacter :
    (complexNormCharacter K L h ho : Kˣ →* ℂˣ).ker = normGroup K L := by
  simp only [complexNormCharacter, Int.ker_unitsCast_comp, normCharacterContinuous]
  rw [normGroup_def, ker_normCharacter (by rwa [← normGroup_def])]
end TauCeti.ClassFieldTheory
