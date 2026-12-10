/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.GaloisCharacter
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.KroneckerWeber

/-!
# Characters of `G_ℚ` with open kernel are Dirichlet characters

Let `R` be a commutative monoid with zero. Every homomorphism `ψ : G_ℚ →* Rˣ` with open kernel is
the Galois character `ε.toGalois ℚ` of a primitive Dirichlet character `ε`, and that character is
unique: its level is determined by `ψ` (`DirichletCharacter.IsPrimitive.level_eq_of_toGalois_eq`)
and, at that level, `ε` is determined by `ψ` (`DirichletCharacter.toGalois_injective`).
Conversely every Galois character of a Dirichlet character has open kernel, so the characters of
`G_ℚ` with open kernel are exactly the Galois characters of Dirichlet characters.

The proof is the Kronecker–Weber theorem: `ψ` is trivial on the kernel of the cyclotomic character
mod some `n` (`TauCeti.ClassFieldTheory.exists_ker_localModularCyclotomicCharacter_le_ker`), so it
factors through the surjection `G_ℚ → (ℤ/n)ˣ`, and the resulting homomorphism
`(ℤ/n)ˣ →* Rˣ` extends by zero to a Dirichlet character of level `n` (`MulChar.ofUnitHom`). Its
primitive character has the same Galois character. No hypothesis on `R` is needed: the values of
`ψ` on units are all that matter.

## Main results

* `DirichletCharacter.exists_isPrimitive_toGalois_eq`: a character of `G_ℚ` with open kernel is
  the Galois character of a primitive Dirichlet character.
* `DirichletCharacter.exists_toGalois_eq_iff_isOpen_ker`: a character of `G_ℚ` is the Galois
  character of a Dirichlet character exactly when its kernel is open.

## References

* L. C. Washington, *Introduction to Cyclotomic Fields*, Chapter 3.
-/

public section

open TauCeti

namespace DirichletCharacter

variable {R : Type*} [CommMonoidWithZero R]

/-- **Characters of `G_ℚ` with open kernel are Dirichlet characters.** A homomorphism
`ψ : G_ℚ →* Rˣ` with open kernel is the Galois character of a primitive Dirichlet character. -/
theorem exists_isPrimitive_toGalois_eq (ψ : Field.absoluteGaloisGroup ℚ →* Rˣ)
    (hψ : IsOpen (ψ.ker : Set (Field.absoluteGaloisGroup ℚ))) :
    ∃ (N : ℕ) (_ : NeZero N) (ε : DirichletCharacter R N), ε.IsPrimitive ∧ ε.toGalois ℚ = ψ := by
  obtain ⟨n, _, hle⟩ := ClassFieldTheory.exists_ker_localModularCyclotomicCharacter_le_ker ψ hψ
  -- `ψ` factors through the cyclotomic character mod `n`, which is surjective.
  let φ : (ZMod n)ˣ →* Rˣ := (localModularCyclotomicCharacter ℚ n).liftOfSurjective
    (surjective_localModularCyclotomicCharacter_rat n) ⟨ψ, hle⟩
  let ε : DirichletCharacter R n := MulChar.ofUnitHom φ
  have hε : ε.toGalois ℚ = ψ := MonoidHom.ext fun σ ↦ Units.ext <| by
    rw [coe_toGalois_apply, MulChar.ofUnitHom_coe, MonoidHom.liftOfRightInverse_comp_apply]
  have : NeZero ε.conductor := ⟨ε.conductor_ne_zero⟩
  refine ⟨ε.conductor, inferInstance, ε.primitiveCharacter, ε.primitiveCharacter_isPrimitive, ?_⟩
  rw [← toGalois_changeLevel _ ℚ ε.conductor_dvd_level, changeLevel_primitiveCharacter, hε]

/-- **The characters of `G_ℚ` with open kernel are the Galois characters of Dirichlet
characters.** -/
theorem exists_toGalois_eq_iff_isOpen_ker (ψ : Field.absoluteGaloisGroup ℚ →* Rˣ) :
    (∃ (N : ℕ) (_ : NeZero N) (ε : DirichletCharacter R N), ε.toGalois ℚ = ψ) ↔
      IsOpen (ψ.ker : Set (Field.absoluteGaloisGroup ℚ)) := by
  refine ⟨fun ⟨N, _, ε, hε⟩ ↦ hε ▸ ε.isOpen_ker_toGalois ℚ, fun hψ ↦ ?_⟩
  obtain ⟨N, hN, ε, -, hε⟩ := exists_isPrimitive_toGalois_eq ψ hψ
  exact ⟨N, hN, ε, hε⟩

end DirichletCharacter
