/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SurfaceGroup.Prym.Basic

/-!
# Deck transformations on algebraic Prym cohomology

This module proves that the conjugation and descended deck actions from
`TauCeti.RepresentationTheory.InversePullback` preserve `compactPrymCohomology φ R`, and defines
`compactPrymDeckRepresentation` by restricting the deck action to this subspace. It also proves
that the Prym stabilizer normalizes the deck action by target conjugation, both on all kernel
characters and on the compact subspace. This compatibility is used to preserve deck-isotypic
components.

## References

* A. Landesman and D. Litt, *Canonical representations of surface groups*, Annals of Mathematics
  199 (2024), Notation 7.1.1 and §7.2.
-/

public section

namespace TauCeti.SurfaceGroup.Orientable

variable {g n : ℕ} {H : Type*} [Group H] (φ : Orientable g n →* H)
  (R : Type*) [Semiring R]

/-- Ambient conjugation preserves compact cohomology for every quotient homomorphism. -/
theorem characterConjugationRepresentation_apply_mem_compactPrymCohomology
    {f : φ.kerCharacters R} (hf : f ∈ compactPrymCohomology φ R) (x : Orientable g n) :
    φ.ker.characterConjugationRepresentation R R x f ∈ compactPrymCohomology φ R := by
  rw [mem_compactPrymCohomology_iff] at hf ⊢
  intro k j m hk
  rw [Subgroup.characterConjugationRepresentation_apply]
  apply hf _ j m
  exact (isConj_iff.mpr ⟨x, by simp [mul_assoc]⟩ : IsConj
    (MulAut.conjNormal x⁻¹ k : Orientable g n) k).trans hk

/-- The deck action preserves compact cohomology. -/
theorem kerCharacterConjugationRepresentation_apply_mem_compactPrymCohomology
    (hφ : Function.Surjective φ)
    {f : φ.kerCharacters R} (hf : f ∈ compactPrymCohomology φ R) (h : H) :
    φ.kerCharacterConjugationRepresentation R R hφ h f ∈ compactPrymCohomology φ R := by
  obtain ⟨x, rfl⟩ := hφ h
  rw [MonoidHom.kerCharacterConjugationRepresentation_apply_image]
  exact characterConjugationRepresentation_apply_mem_compactPrymCohomology φ R hf x

/-- The deck representation restricted to compact cohomology. -/
noncomputable def compactPrymDeckRepresentation (hφ : Function.Surjective φ) :
    Representation R H (compactPrymCohomology φ R) :=
  (φ.kerCharacterConjugationRepresentation R R hφ).subrepresentation (compactPrymCohomology φ R)
    (fun h _ hf ↦ kerCharacterConjugationRepresentation_apply_mem_compactPrymCohomology φ R hφ hf h)

/-- The compact deck representation is the restriction of the action on all kernel characters. -/
@[simp]
theorem coe_compactPrymDeckRepresentation_apply (hφ : Function.Surjective φ) (h : H)
    (f : compactPrymCohomology φ R) :
    (compactPrymDeckRepresentation φ R hφ h f : φ.kerCharacters R) =
      φ.kerCharacterConjugationRepresentation R R hφ h f := (rfl)

/-- The deck transformation `φ y` evaluates a compact character at the conjugate `y⁻¹ k y`. -/
theorem compactPrymDeckRepresentation_apply_image_apply (hφ : Function.Surjective φ)
    (y : Orientable g n) (f : compactPrymCohomology φ R) (k : φ.ker) :
    (compactPrymDeckRepresentation φ R hφ (φ y) f : φ.kerCharacters R) (Additive.ofMul k) =
      (f : φ.kerCharacters R)
        (Additive.ofMul ⟨y⁻¹ * k * y, φ.normal_ker.conj_mem' _ k.property y⟩) := by
  rw [coe_compactPrymDeckRepresentation_apply,
    MonoidHom.kerCharacterConjugationRepresentation_apply_image,
    Subgroup.characterConjugationRepresentation_apply]
  congr 2
  ext
  simp

/-- The Prym stabilizer action normalizes the deck action by target conjugation. -/
theorem prymCohomologyRepresentation_mul_kerCharacterConjugationRepresentation
    (hφ : Function.Surjective φ) (γ : prymStabilizer φ) (h : H)
    (hh : φ.comp γ.val.toMonoidHom = (MulAut.conj h).toMonoidHom.comp φ) (a : H) :
    prymCohomologyRepresentation φ R γ * φ.kerCharacterConjugationRepresentation R R hφ a =
      φ.kerCharacterConjugationRepresentation R R hφ (h * a * h⁻¹) *
        prymCohomologyRepresentation φ R γ := by
  apply LinearMap.ext
  intro f
  simpa only [mul_apply_eq_comp, prymCohomologyRepresentation_apply] using
    LinearMap.congr_fun
      (φ.conjClassStabilizerRepresentation_mul_kerCharacterConjugationRepresentation
        R R hφ (Subgroup.inclusion (prymStabilizer_le_conjClassStabilizer φ) γ) h hh a) f

/-- The compact stabilizer action normalizes the compact deck action by target conjugation. -/
theorem compactPrymCohomologyRepresentation_mul_compactPrymDeckRepresentation
    (hφ : Function.Surjective φ) (γ : prymStabilizer φ) (h : H)
    (hh : φ.comp γ.val.toMonoidHom = (MulAut.conj h).toMonoidHom.comp φ) (a : H) :
    compactPrymCohomologyRepresentation φ R γ * compactPrymDeckRepresentation φ R hφ a =
      compactPrymDeckRepresentation φ R hφ (h * a * h⁻¹) *
        compactPrymCohomologyRepresentation φ R γ := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  simp only [mul_apply_eq_comp, coe_compactPrymCohomologyRepresentation_apply,
    coe_compactPrymDeckRepresentation_apply]
  exact LinearMap.congr_fun
    (prymCohomologyRepresentation_mul_kerCharacterConjugationRepresentation φ R hφ γ h hh a) f

end TauCeti.SurfaceGroup.Orientable
