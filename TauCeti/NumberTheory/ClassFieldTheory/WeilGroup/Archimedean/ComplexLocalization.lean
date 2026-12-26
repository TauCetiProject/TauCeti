/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Complex.ArchimedeanCharacter
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.ArtinMap

/-!
# Arithmetic localization of complex characters

For a complex place the arithmetic inverse Artin map negates both character parameters.
Conjugation negates only the angular weight. Thus the two operations agree precisely on
the purely angular characters, including the infinity types of the form `(z / conj z)^k`.
-/

public section

open scoped ComplexConjugate

namespace TauCeti.ClassFieldTheory.WeilGroupComplex

/-- Arithmetic localization negates the radial exponent and the angular weight. -/
theorem complexUnitsCharacter_localWeilArtinEquiv_symm (s : ℂ) (k : ℤ) (w : WeilGroupComplex) :
    complexUnitsCharacter s k (localWeilArtinEquiv.symm w) =
      complexUnitsCharacter (-s) (-k) w := by
  rw [localWeilArtinEquiv_symm_apply, map_inv]
  rw [← complexUnitsCharacterEquiv_apply, ← complexUnitsCharacterEquiv_apply]
  exact DFunLike.congr_fun (map_inv complexUnitsCharacterEquiv (.ofAdd (s, k))).symm w

/-- Arithmetic localization agrees with conjugation exactly for angular characters. -/
theorem complexUnitsCharacter_localWeilArtinEquiv_symm_eq_conj_iff (s : ℂ) (k : ℤ) :
    (∀ w : WeilGroupComplex, complexUnitsCharacter s k (localWeilArtinEquiv.symm w) =
      complexUnitsCharacter s k (Units.map (starRingEnd ℂ : ℂ →* ℂ) w)) ↔ s = 0 := by
  simp only [complexUnitsCharacter_localWeilArtinEquiv_symm, complexUnitsCharacter_map_conj]
  rw [← DFunLike.ext_iff, complexUnitsCharacter_inj, CharZero.neg_eq_self_iff, eq_self, and_true]

/-- Only the trivial continuous complex character has identical arithmetic and geometric
localizations. -/
theorem comp_localWeilArtinEquiv_symm_eq_self_iff (χ : ℂˣ →ₜ* ℂˣ) :
    (∀ w : WeilGroupComplex, χ (localWeilArtinEquiv.symm w) = χ w) ↔ χ = 1 := by
  obtain ⟨s, k, rfl⟩ := exists_eq_complexUnitsCharacter χ
  simp only [complexUnitsCharacter_localWeilArtinEquiv_symm]
  have h : complexUnitsCharacter 0 0 = 1 := by
    rw [← complexUnitsCharacterEquiv_apply]
    exact map_one complexUnitsCharacterEquiv
  rw [← DFunLike.ext_iff, complexUnitsCharacter_inj, CharZero.neg_eq_self_iff,
    CharZero.neg_eq_self_iff, ← h, complexUnitsCharacter_inj]

/-- The infinity type `(z / conj z)^k` of a conjugate self-dual character localizes with
exponent `-k` at a complex place. -/
theorem coe_complexUnitsCharacter_two_mul_localWeilArtinEquiv_symm (k : ℤ)
    (w : WeilGroupComplex) :
    (complexUnitsCharacter 0 (2 * k) (localWeilArtinEquiv.symm w) : ℂ) =
      ((w : ℂ) / conj (w : ℂ)) ^ (-k) := by
  rw [complexUnitsCharacter_localWeilArtinEquiv_symm, div_zpow, div_eq_mul_inv, ← zpow_neg]
  simpa [show -k - k = -(2 * k) by omega] using coe_complexUnitsCharacter_intCast (-k) k w

end TauCeti.ClassFieldTheory.WeilGroupComplex
