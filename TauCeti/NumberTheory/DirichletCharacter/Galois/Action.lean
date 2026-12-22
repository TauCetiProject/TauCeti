/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import TauCeti.NumberTheory.MulChar.Galois.Action
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.Conductor

/-!
# The Galois action on Dirichlet characters

An automorphism `σ` of the algebraic numbers `ℚᵃˡᵍ ⊆ ℂ` acts on complex Dirichlet characters
through their values (`MulChar.instMulDistribMulActionAlgEquivAlgebraicClosure`). The conjugate
`σ • χ` is `χ` composed with an automorphism of `ℂ` extending `σ`
(`MulChar.exists_ringEquiv_smul_eq_ringHomComp`), so conjugation preserves primitivity and
commutes with raising the level.

## Main results

* `DirichletCharacter.isPrimitive_smul_iff`: the conjugate of a character is primitive exactly
  when the character is.
* `DirichletCharacter.changeLevel_smul`: raising the level commutes with Galois conjugation.
-/

public section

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
