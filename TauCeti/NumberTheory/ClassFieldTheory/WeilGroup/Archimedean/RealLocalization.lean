/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.ArtinMap
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.Character

/-!
# Arithmetic localization of characters at a real place

Pulling a character of ℝˣ back along inverse arithmetic reciprocity reverses its radial
exponent and preserves its parity. Restriction to the complex Weil group forgets exactly
the parity. In particular, arithmetic and geometric localization agree precisely for
the characters that factor through the sign.
-/

public section

namespace TauCeti.ClassFieldTheory.WeilGroupReal

/-- The local character correspondence for arithmetic reciprocity at a real place. -/
noncomputable def arithmeticLocalization (A : Type*) [CommGroup A] [TopologicalSpace A] :
    (ℝˣ →ₜ* A) ≃ (WeilGroupReal →ₜ* A) :=
  (Function.Involutive.toPerm (fun χ : ℝˣ →ₜ* A ↦ χ.comp (ContinuousMonoidHom.inv ℝˣ))
    (by
      intro χ
      refine DFunLike.ext _ _ fun x ↦ ?_
      exact congrArg χ (inv_inv x))).trans (compNormHomEquiv A)

/-- Arithmetic localization evaluates the character on the inverse Artin image of the
abelianization class. -/
theorem arithmeticLocalization_apply {A : Type*} [CommGroup A] [TopologicalSpace A]
    (χ : ℝˣ →ₜ* A) (w : WeilGroupReal) :
    arithmeticLocalization A χ w = χ (localWeilArtinEquiv.symm w) := by
  rw [localWeilArtinEquiv_symm_mk, arithmeticLocalization, Equiv.trans_apply,
    compNormHomEquiv_apply]
  change χ (normHom w)⁻¹ = _
  rw [normHom_apply]

/-- Arithmetic reciprocity negates the exponent of the absolute value but fixes the sign. -/
@[simp]
theorem arithmeticLocalization_realUnitsCharacter (s : ℂ) (ε : ZMod 2) :
    arithmeticLocalization ℂˣ (realUnitsCharacter s ε) = character (-s) ε := by
  refine DFunLike.ext _ _ fun w ↦ ?_
  rw [arithmeticLocalization_apply, localWeilArtinEquiv_symm_mk, map_inv, character_apply,
    ← realUnitsCharacterEquiv_apply, ← realUnitsCharacterEquiv_apply]
  have h := (map_inv realUnitsCharacterEquiv (.ofAdd (s, ε))).symm
  rw [show (-s, ε) = -(s, ε) from Prod.ext rfl (ZMod.neg_eq_self_mod_two ε).symm]
  exact DFunLike.congr_fun h (norm w)

/-- Two localized characters agree on the complex subgroup exactly when their radial
exponents agree, independently of their signs. -/
theorem arithmeticLocalization_eq_on_includeComplex_iff (s t : ℂ) (ε η : ZMod 2) :
    (∀ z, arithmeticLocalization ℂˣ (realUnitsCharacter s ε) (includeComplex z) =
      arithmeticLocalization ℂˣ (realUnitsCharacter t η) (includeComplex z)) ↔ s = t := by
  simp only [arithmeticLocalization_realUnitsCharacter, character_includeComplex]
  rw [← DFunLike.ext_iff, complexUnitsCharacter_inj]
  simp

/-- The trivial and sign characters are exactly those on which arithmetic and geometric
reciprocity give the same real Weil parameter. -/
theorem arithmeticLocalization_eq_comp_normHom_iff (χ : ℝˣ →ₜ* ℂˣ) :
    arithmeticLocalization ℂˣ χ = χ.comp normHom ↔
      ∃ ε, χ = realUnitsCharacter 0 ε := by
  obtain ⟨s, ε, rfl⟩ := exists_eq_realUnitsCharacter χ
  rw [arithmeticLocalization_realUnitsCharacter, DFunLike.ext_iff]
  simp only [ContinuousMonoidHom.coe_comp, Function.comp_apply, normHom_apply, ← character_apply]
  rw [← DFunLike.ext_iff, character_inj]
  simp only [realUnitsCharacter_inj, CharZero.neg_eq_self_iff]
  simp

end TauCeti.ClassFieldTheory.WeilGroupReal
