/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.Primitive.Bundle
public import TauCeti.NumberTheory.MulChar.GaloisAction
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.Conductor

/-!
# The Galois action on primitive Dirichlet characters

An automorphism `σ` of the algebraic numbers `ℚᵃˡᵍ ⊆ ℂ` acts on Dirichlet characters through their
values (`MulChar.instMulDistribMulActionAlgEquivAlgebraicClosure`). Conjugation by `σ` preserves
primitivity and commutes with raising the level, so it acts on the primitive characters bundled
with their conductor (`TauCeti.PrimitiveDirichletCharacter`), level by level, and by automorphisms
of their group. This is the action of `Gal(ℚᵃˡᵍ/ℚ)` on characters in the composition law of the
inner twists of a newform.

## Main definitions

* `TauCeti.PrimitiveDirichletCharacter.instMulDistribMulActionAlgEquivAlgebraicClosure`: the
  action of `ℚᵃˡᵍ ≃ₐ[ℚ] ℚᵃˡᵍ` on the group of primitive Dirichlet characters.

## Main results

* `DirichletCharacter.isPrimitive_smul_iff`, `DirichletCharacter.changeLevel_smul`: Galois
  conjugation preserves primitivity and commutes with raising the level.
* `TauCeti.PrimitiveDirichletCharacter.level_smul`,
  `TauCeti.PrimitiveDirichletCharacter.character_smul`: the conjugate of a bundle has the same
  level and the conjugate character.
* `TauCeti.PrimitiveDirichletCharacter.of_smul`: the bundle of the conjugate of a character is the
  conjugate of its bundle.

## References

* K. A. Ribet, *Twists of modular forms and endomorphisms of abelian varieties*, Math. Ann. 253
  (1980), for the action of `Gal(ℚᵃˡᵍ/ℚ)` on characters in the group of inner twists.
-/

public section

open DirichletCharacter

namespace DirichletCharacter

variable {N M : ℕ}

/-- The Galois conjugate of a Dirichlet character is primitive exactly when the character is. -/
@[simp]
theorem isPrimitive_smul_iff (σ : algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ)
    (χ : DirichletCharacter ℂ N) : (σ • χ).IsPrimitive ↔ χ.IsPrimitive := by
  obtain ⟨τ, -, hτ⟩ := MulChar.exists_ringEquiv_smul_eq_ringHomComp σ
  rw [hτ]
  exact isPrimitive_ringHomComp_iff χ _ τ.injective

/-- Raising the level commutes with Galois conjugation. -/
theorem changeLevel_smul (h : N ∣ M) (σ : algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ)
    (χ : DirichletCharacter ℂ N) : changeLevel h (σ • χ) = σ • changeLevel h χ := by
  obtain ⟨τ, -, hτ⟩ := MulChar.exists_ringEquiv_smul_eq_ringHomComp σ
  rw [hτ, hτ, changeLevel_ringHomComp]

end DirichletCharacter

namespace TauCeti.PrimitiveDirichletCharacter

variable {N : ℕ}

/-- **The Galois action on primitive characters.** An automorphism `σ` of the algebraic numbers
`ℚᵃˡᵍ ⊆ ℂ` acts on a primitive character through its values; the conjugate is primitive of the same
level. -/
noncomputable instance :
    SMul (algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ) PrimitiveDirichletCharacter :=
  ⟨fun σ ψ ↦ ⟨ψ.level, σ • ψ.character, (isPrimitive_smul_iff σ _).mpr ψ.isPrimitive⟩⟩

/-- The Galois action preserves levels. -/
@[simp]
theorem level_smul (σ : algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ)
    (ψ : PrimitiveDirichletCharacter) : (σ • ψ).level = ψ.level :=
  (rfl)

/-- The character of `σ • ψ` is the conjugate by `σ` of the character of `ψ`. -/
@[simp]
theorem character_smul (σ : algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ)
    (ψ : PrimitiveDirichletCharacter) : (σ • ψ).character = σ • ψ.character :=
  (rfl)

/-- The bundle of the Galois conjugate of a character is the conjugate of its bundle. -/
@[simp]
theorem of_smul [NeZero N] (σ : algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ)
    (χ : DirichletCharacter ℂ N) : of (σ • χ) = σ • of χ :=
  of_eq_iff.mpr ⟨level_smul σ (of χ) ▸ level_of_dvd χ, by
    rw [character_smul, changeLevel_smul, changeLevel_character_of]⟩

/-- **The Galois action on primitive characters** is an action by group automorphisms. Each law
is read on the characters through `of_smul`. -/
noncomputable instance instMulDistribMulActionAlgEquivAlgebraicClosure :
    MulDistribMulAction (algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ)
      PrimitiveDirichletCharacter where
  one_smul ψ := by
    rw [← of_character ψ, ← of_smul, one_smul]
  mul_smul σ τ ψ := by
    rw [← of_character ψ, ← of_smul, ← of_smul, ← of_smul, mul_smul]
  smul_one σ := by
    rw [← of_one (N := 1), ← of_smul, smul_one]
  smul_mul σ ψ ψ' := by
    rw [mul_def, ← of_smul, DirichletCharacter.mul, smul_mul', ← changeLevel_smul,
      ← changeLevel_smul, of_changeLevel_mul_changeLevel, of_smul, of_smul, of_character,
      of_character]

end TauCeti.PrimitiveDirichletCharacter
