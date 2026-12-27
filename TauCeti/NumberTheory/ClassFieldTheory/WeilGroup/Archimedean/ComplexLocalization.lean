/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Complex.ArchimedeanCharacter
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.Artin.Map

import Mathlib.Analysis.Complex.Polynomial.Basic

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
  rw [localWeilArtinEquiv_symm_apply, map_inv, complexUnitsCharacter_neg, inv_apply]

/-- Arithmetic localization agrees with conjugation exactly for angular characters. -/
theorem complexUnitsCharacter_localWeilArtinEquiv_symm_eq_map_conj_iff (s : ℂ) (k : ℤ) :
    (∀ w : WeilGroupComplex, complexUnitsCharacter s k (localWeilArtinEquiv.symm w) =
      complexUnitsCharacter s k (Units.map (starRingEnd ℂ : ℂ →* ℂ) w)) ↔ s = 0 := by
  simp only [complexUnitsCharacter_localWeilArtinEquiv_symm, complexUnitsCharacter_map_conj]
  rw [← DFunLike.ext_iff, complexUnitsCharacter_inj, CharZero.neg_eq_self_iff, eq_self, and_true]

/-- A monoid homomorphism agrees with its arithmetic localization precisely when it is
trivial, since every nonzero complex number is a square. -/
theorem forall_apply_localWeilArtinEquiv_symm_eq_iff {G : Type*} [Monoid G] (χ : ℂˣ →* G) :
    (∀ w : WeilGroupComplex, χ (localWeilArtinEquiv.symm w) = χ w) ↔ χ = 1 := by
  constructor
  · intro h
    ext w
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (w : ℂ) zero_lt_two
    obtain ⟨u, hu⟩ := (exists_unit_eq_pow_iff (a := w) (n := 2)).mpr ⟨z, hz.symm⟩
    rw [hu, sq, map_mul, one_apply]
    calc
      χ u * χ u = χ (localWeilArtinEquiv.symm u) * χ u := congrArg (· * χ u) (h u).symm
      _ = 1 := by rw [localWeilArtinEquiv_symm_apply, ← map_mul, inv_mul_cancel, map_one]
  · rintro rfl w
    simp

/-- The infinity type `(z / conj z)^k` of a conjugate self-dual character localizes with
exponent `-k` at a complex place. -/
theorem coe_complexUnitsCharacter_zero_two_mul_localWeilArtinEquiv_symm (k : ℤ)
    (w : WeilGroupComplex) :
    (complexUnitsCharacter 0 (2 * k) (localWeilArtinEquiv.symm w) : ℂ) =
      ((w : ℂ) / conj (w : ℂ)) ^ (-k) := by
  rw [complexUnitsCharacter_localWeilArtinEquiv_symm, neg_zero, ← mul_neg,
    coe_complexUnitsCharacter_zero_two_mul]

end TauCeti.ClassFieldTheory.WeilGroupComplex
