/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SurfaceGroup.Prym.Basic

/-!
# Deck transformations on algebraic Prym cohomology

The surface group acts on its kernel characters by inverse conjugation. Kernel elements act
trivially, so for a surjective quotient `φ` this descends to an action of its target, the deck
group in the finite-cover case. The compact subspace is invariant. A Prym stabilizer element
conjugates the deck action through the corresponding inner automorphism of the target; this is
the compatibility used to preserve deck-isotypic components.

## References

* A. Landesman and D. Litt, *Canonical representations of surface groups*, Annals of Mathematics
  199 (2024), Notation 7.1.1 and §7.2.
-/

public section

namespace TauCeti.SurfaceGroup.Orientable

variable {g n : ℕ} {H : Type*} [Group H] (φ : Orientable g n →* H)
  (R : Type*) [Semiring R]

/-- The deck action preserves compact cohomology. -/
theorem prymDeckRepresentation_apply_mem_compactPrymCohomology (hφ : Function.Surjective φ)
    {f : φ.kerCharacters R} (hf : f ∈ compactPrymCohomology φ R) (h : H) :
    φ.kerCharacterConjugationRepresentation R R hφ h f ∈ compactPrymCohomology φ R := by
  obtain ⟨x, rfl⟩ := hφ h
  rw [MonoidHom.kerCharacterConjugationRepresentation_apply_image]
  rw [characterConjugationRepresentation_eq_comp_prymInner (pureMappingClassAut g n) φ
    range_conj_le_pureMappingClassAut, MonoidHom.comp_apply]
  exact prymCohomologyRepresentation_apply_mem_compactPrymCohomology φ R hf
    (prymInner (pureMappingClassAut g n) φ range_conj_le_pureMappingClassAut x)

/-- The deck representation restricted to compact cohomology. -/
noncomputable def compactPrymDeckRepresentation (hφ : Function.Surjective φ) :
    Representation R H (compactPrymCohomology φ R) :=
  (φ.kerCharacterConjugationRepresentation R R hφ).subrepresentation (compactPrymCohomology φ R)
    (fun h _ hf ↦ prymDeckRepresentation_apply_mem_compactPrymCohomology φ R hφ hf h)

/-- The compact deck representation is the restriction of the action on all kernel characters. -/
@[simp]
theorem coe_compactPrymDeckRepresentation_apply (hφ : Function.Surjective φ) (h : H)
    (f : compactPrymCohomology φ R) :
    (compactPrymDeckRepresentation φ R hφ h f : φ.kerCharacters R) =
      φ.kerCharacterConjugationRepresentation R R hφ h f := (rfl)

/-- The compact stabilizer action normalizes the compact deck action by target conjugation. -/
theorem compactPrymCohomologyRepresentation_mul_compactPrymDeckRepresentation
    (hφ : Function.Surjective φ) (γ : prymStabilizer (pureMappingClassAut g n) φ) (h : H)
    (hh : φ.comp γ.val.val.toMonoidHom = (MulAut.conj h).toMonoidHom.comp φ) (a : H) :
    compactPrymCohomologyRepresentation φ R γ * compactPrymDeckRepresentation φ R hφ a =
      compactPrymDeckRepresentation φ R hφ (h * a * h⁻¹) *
        compactPrymCohomologyRepresentation φ R γ := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  simp only [mul_apply_eq_comp, coe_compactPrymCohomologyRepresentation_apply,
    coe_compactPrymDeckRepresentation_apply]
  exact LinearMap.congr_fun
    (prymCohomologyRepresentation_mul_kerCharacterConjugationRepresentation
      (pureMappingClassAut g n) φ R R hφ γ h hh a) f

end TauCeti.SurfaceGroup.Orientable
