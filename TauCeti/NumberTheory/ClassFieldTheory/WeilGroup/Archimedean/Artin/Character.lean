/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.Artin.Map
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.Character

/-!
# Arithmetic reciprocity of characters at a real place

Pulling a character of ℝˣ back along inverse arithmetic reciprocity reverses its radial
exponent and preserves its parity. In particular, arithmetic and geometric reciprocity
agree precisely for the characters that factor through the sign.
-/

public section

namespace TauCeti.ClassFieldTheory.WeilGroupReal

/-- For any commutative group `A` with a topology, pullback along inverse arithmetic
reciprocity identifies continuous homomorphisms from `ℝˣ` to `A` with those from the real
Weil group to `A`. It sends `χ` to `w ↦ χ (norm w)⁻¹`, inverting the value of the norm pullback. -/
noncomputable def localWeilArtinCharacterEquiv (A : Type*) [CommGroup A] [TopologicalSpace A] :
    (ℝˣ →ₜ* A) ≃ (WeilGroupReal →ₜ* A) :=
  (Function.Involutive.toPerm (fun χ : ℝˣ →ₜ* A ↦ χ.comp (ContinuousMonoidHom.inv ℝˣ))
    (by
      intro χ
      refine DFunLike.ext _ _ fun x ↦ ?_
      simp)).trans (compNormHomEquiv A)

/-- Arithmetic reciprocity evaluates the character on the inverse Artin image of the
abelianization class. -/
@[simp]
theorem localWeilArtinCharacterEquiv_apply {A : Type*} [CommGroup A] [TopologicalSpace A]
    (χ : ℝˣ →ₜ* A) (w : WeilGroupReal) :
    localWeilArtinCharacterEquiv A χ w = χ (localWeilArtinEquiv.symm w) := by
  rw [localWeilArtinEquiv_symm_mk, localWeilArtinCharacterEquiv, Equiv.trans_apply,
    compNormHomEquiv_apply]
  simp [Function.Involutive.toPerm, normHom_apply]

section

variable {A : Type*} [CommGroup A] [TopologicalSpace A]

/-- Descent along the norm in the arithmetic convention inverts the value. -/
@[simp]
theorem localWeilArtinCharacterEquiv_symm_apply_norm (χ : WeilGroupReal →ₜ* A)
    (w : WeilGroupReal) :
    (localWeilArtinCharacterEquiv A).symm χ (norm w) = (χ w)⁻¹ := by
  have h := DFunLike.congr_fun ((localWeilArtinCharacterEquiv A).apply_symm_apply χ) w
  rw [localWeilArtinCharacterEquiv_apply, localWeilArtinEquiv_symm_mk, map_inv] at h
  exact inv_eq_iff_eq_inv.mp h

/-- Arithmetic reciprocity preserves the trivial character. -/
@[simp]
theorem localWeilArtinCharacterEquiv_one : localWeilArtinCharacterEquiv A 1 = 1 := by
  ext w
  simp

/-- Arithmetic reciprocity preserves products of characters. -/
@[simp]
theorem localWeilArtinCharacterEquiv_mul [ContinuousMul A] (χ ψ : ℝˣ →ₜ* A) :
    localWeilArtinCharacterEquiv A (χ * ψ) =
      localWeilArtinCharacterEquiv A χ * localWeilArtinCharacterEquiv A ψ := by
  ext w
  simp

/-- Arithmetic reciprocity commutes with inversion of characters. -/
@[simp]
theorem localWeilArtinCharacterEquiv_inv [IsTopologicalGroup A] (χ : ℝˣ →ₜ* A) :
    localWeilArtinCharacterEquiv A χ⁻¹ = (localWeilArtinCharacterEquiv A χ)⁻¹ := by
  ext w
  simp

end

/-- Arithmetic reciprocity negates the exponent of the absolute value but fixes the sign. -/
@[simp]
theorem localWeilArtinCharacterEquiv_realUnitsCharacter (s : ℂ) (ε : ZMod 2) :
    localWeilArtinCharacterEquiv ℂˣ (realUnitsCharacter s ε) = character (-s) ε := by
  refine DFunLike.ext _ _ fun w ↦ ?_
  rw [localWeilArtinCharacterEquiv_apply, localWeilArtinEquiv_symm_mk, map_inv, character_apply,
    realUnitsCharacter_neg]
  simp

/-- The inverse arithmetic correspondence also reverses the radial exponent. -/
@[simp]
theorem localWeilArtinCharacterEquiv_symm_character (s : ℂ) (ε : ZMod 2) :
    (localWeilArtinCharacterEquiv ℂˣ).symm (character s ε) = realUnitsCharacter (-s) ε := by
  rw [Equiv.symm_apply_eq, localWeilArtinCharacterEquiv_realUnitsCharacter, neg_neg]

/-- The trivial and sign characters are exactly those on which arithmetic and geometric
reciprocity give the same real Weil parameter. -/
theorem localWeilArtinCharacterEquiv_eq_comp_normHom_iff (χ : ℝˣ →ₜ* ℂˣ) :
    localWeilArtinCharacterEquiv ℂˣ χ = χ.comp normHom ↔
      ∃ ε, χ = realUnitsCharacter 0 ε := by
  obtain ⟨s, ε, rfl⟩ := exists_eq_realUnitsCharacter χ
  rw [localWeilArtinCharacterEquiv_realUnitsCharacter, DFunLike.ext_iff]
  simp only [ContinuousMonoidHom.coe_comp, Function.comp_apply, normHom_apply, ← character_apply]
  rw [← DFunLike.ext_iff, character_inj]
  simp only [realUnitsCharacter_inj, CharZero.neg_eq_self_iff]
  simp

end TauCeti.ClassFieldTheory.WeilGroupReal
