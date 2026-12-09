/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Nat.GCD
public import TauCeti.NumberTheory.DirichletCharacter.Primitive.Bundle
public import TauCeti.NumberTheory.MulChar.GaloisAction
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.FieldTheory.IsAlgClosed.Automorphism
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.Conductor

/-!
# The group of primitive Dirichlet characters and its Galois action

A Dirichlet character is identified with the primitive character inducing it, bundled with its
conductor (`TauCeti.PrimitiveDirichletCharacter`). The product of two bundles `ψ` and `ψ'` is the
bundle of the product of their characters at the common modulus `lcm(cond ψ, cond ψ')`
(`DirichletCharacter.mul`), that is, the primitive character inducing it. With the trivial bundle
and the inverse character this makes the bundles a commutative group: the group of Dirichlet
characters, two characters being identified when they agree at a common level. Its product can
be read at any common multiple of the levels
(`TauCeti.PrimitiveDirichletCharacter.changeLevel_character_mul`).

An automorphism `σ` of the algebraic numbers `ℚᵃˡᵍ ⊆ ℂ` acts on Dirichlet characters through their
values (`MulChar.instMulDistribMulActionAlgEquivAlgebraicClosure`). Conjugation by `σ` preserves
primitivity and commutes with raising the level, so it acts on the bundles, level by level, and
by group automorphisms. This is the action of `Gal(ℚᵃˡᵍ/ℚ)` on characters in the composition law of
the inner twists of a newform.

## Main definitions

* `TauCeti.PrimitiveDirichletCharacter.instCommGroup`: the group of primitive Dirichlet
  characters.
* `TauCeti.PrimitiveDirichletCharacter.instMulDistribMulActionAlgEquivAlgebraicClosure`: the
  action of `ℚᵃˡᵍ ≃ₐ[ℚ] ℚᵃˡᵍ` on it.

## Main results

* `TauCeti.PrimitiveDirichletCharacter.of_changeLevel_mul_changeLevel`,
  `TauCeti.PrimitiveDirichletCharacter.of_mul`: the bundle of a product of characters is the
  product of their bundles.
* `TauCeti.PrimitiveDirichletCharacter.changeLevel_character_mul`: at a common multiple of the
  levels, the character of `ψψ'` is the product of the characters of `ψ` and `ψ'`.
* `DirichletCharacter.isPrimitive_smul_iff`, `DirichletCharacter.changeLevel_smul`: Galois
  conjugation preserves primitivity and commutes with raising the level.
* `TauCeti.PrimitiveDirichletCharacter.level_smul`,
  `TauCeti.PrimitiveDirichletCharacter.character_smul`: the conjugate of a bundle has the same
  level and the conjugate character.

## References

* K. A. Ribet, *Twists of modular forms and endomorphisms of abelian varieties*, Math. Ann. 253
  (1980), for the action of `Gal(ℚᵃˡᵍ/ℚ)` on characters in the group of inner twists.
-/

public section

open DirichletCharacter

namespace DirichletCharacter

variable {N M : ℕ}

/-- The Galois conjugate of a Dirichlet character is primitive exactly when the character is. -/
theorem isPrimitive_smul_iff (σ : algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ)
    (χ : DirichletCharacter ℂ N) : (σ • χ).IsPrimitive ↔ χ.IsPrimitive := by
  obtain ⟨τ, hτ⟩ := σ.exists_algEquiv_apply_algebraMap (Ω := ℂ)
  rw [MulChar.smul_eq_ringHomComp σ χ (τ := τ.toRingEquiv) hτ]
  exact isPrimitive_ringHomComp_iff χ _ τ.injective

/-- Raising the level commutes with Galois conjugation. -/
theorem changeLevel_smul (h : N ∣ M) (σ : algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ)
    (χ : DirichletCharacter ℂ N) : changeLevel h (σ • χ) = σ • changeLevel h χ := by
  obtain ⟨τ, hτ⟩ := σ.exists_algEquiv_apply_algebraMap (Ω := ℂ)
  rw [MulChar.smul_eq_ringHomComp σ χ (τ := τ.toRingEquiv) hτ,
    MulChar.smul_eq_ringHomComp σ _ (τ := τ.toRingEquiv) hτ, changeLevel_ringHomComp]

end DirichletCharacter

namespace TauCeti.PrimitiveDirichletCharacter

variable {N M L : ℕ}

/-! ### The product -/

/-- **The product of primitive Dirichlet characters**: the primitive character inducing the
product of their characters at the least common multiple of their levels. -/
noncomputable instance : Mul PrimitiveDirichletCharacter :=
  ⟨fun ψ ψ' ↦ of (ψ.character.mul ψ'.character)⟩

/-- The product of bundles is the bundle of the product of their characters at the least
common multiple of their levels. -/
theorem mul_def (ψ ψ' : PrimitiveDirichletCharacter) :
    ψ * ψ' = of (ψ.character.mul ψ'.character) :=
  (rfl)

/-- The level of a product of bundles divides every common multiple of their levels. -/
theorem level_mul_dvd {ψ ψ' : PrimitiveDirichletCharacter} (h : (ψ.level : ℕ) ∣ L)
    (h' : (ψ'.level : ℕ) ∣ L) : ((ψ * ψ').level : ℕ) ∣ L :=
  (level_of_dvd _).trans (Nat.lcm_dvd h h')

/-- **Products of bundles, read at a common multiple of the levels**: there the character of
`ψψ'` is the product of the characters of `ψ` and `ψ'`. -/
theorem changeLevel_character_mul {ψ ψ' : PrimitiveDirichletCharacter} (h : (ψ.level : ℕ) ∣ L)
    (h' : (ψ'.level : ℕ) ∣ L) :
    changeLevel (level_mul_dvd h h') (ψ * ψ').character =
      changeLevel h ψ.character * changeLevel h' ψ'.character := by
  have h₀ : ((ψ * ψ').level : ℕ) ∣ (ψ.level : ℕ).lcm ψ'.level := level_of_dvd _
  rw [changeLevel_trans _ h₀ (Nat.lcm_dvd h h'), show changeLevel h₀ (ψ * ψ').character =
    ψ.character.mul ψ'.character from changeLevel_character_of _, DirichletCharacter.mul, map_mul,
    ← changeLevel_trans, ← changeLevel_trans]

/-- **The bundle of a product, read at any common multiple of the levels**, is the product of
the bundles. -/
theorem of_changeLevel_mul_changeLevel [NeZero N] [NeZero M] [NeZero L] (hN : N ∣ L)
    (hM : M ∣ L) (χ : DirichletCharacter ℂ N) (χ' : DirichletCharacter ℂ M) :
    of (changeLevel hN χ * changeLevel hM χ') = of χ * of χ' :=
  of_eq_iff.mpr ⟨level_mul_dvd ((level_of_dvd χ).trans hN) ((level_of_dvd χ').trans hM), by
    rw [changeLevel_character_mul ((level_of_dvd χ).trans hN) ((level_of_dvd χ').trans hM),
      changeLevel_trans _ (level_of_dvd χ) hN, changeLevel_trans _ (level_of_dvd χ') hM,
      changeLevel_character_of, changeLevel_character_of]⟩

/-- At a fixed level, the bundle of a product of characters is the product of their bundles. -/
@[simp]
theorem of_mul [NeZero N] (χ χ' : DirichletCharacter ℂ N) : of (χ * χ') = of χ * of χ' := by
  simpa only [changeLevel_self] using of_changeLevel_mul_changeLevel dvd_rfl dvd_rfl χ χ'

/-- **The group of primitive Dirichlet characters.** Characters are identified with the
primitive characters inducing them; the product is the primitive character inducing the product
at a common modulus, and the inverse is the inverse character. -/
noncomputable instance instCommGroup : CommGroup PrimitiveDirichletCharacter where
  mul_assoc ψ₁ ψ₂ ψ₃ := by
    have h₁ := dvd_mul_of_dvd_left (dvd_mul_right (ψ₁.level : ℕ) ψ₂.level) ψ₃.level
    have h₂ := dvd_mul_of_dvd_left (dvd_mul_left (ψ₂.level : ℕ) ψ₁.level) ψ₃.level
    have h₃ := dvd_mul_left (ψ₃.level : ℕ) (ψ₁.level * ψ₂.level)
    refine eq_of_changeLevel_eq (level_mul_dvd (level_mul_dvd h₁ h₂) h₃)
      (level_mul_dvd h₁ (level_mul_dvd h₂ h₃)) ?_
    rw [changeLevel_character_mul (level_mul_dvd h₁ h₂) h₃, changeLevel_character_mul h₁ h₂,
      changeLevel_character_mul h₁ (level_mul_dvd h₂ h₃), changeLevel_character_mul h₂ h₃]
    exact mul_assoc _ _ _
  one_mul ψ := by
    refine eq_of_changeLevel_eq (level_mul_dvd (one_dvd _) dvd_rfl) dvd_rfl ?_
    rw [changeLevel_character_mul (one_dvd _) dvd_rfl, character_one, map_one, one_mul]
  mul_one ψ := by
    refine eq_of_changeLevel_eq (level_mul_dvd dvd_rfl (one_dvd _)) dvd_rfl ?_
    rw [changeLevel_character_mul dvd_rfl (one_dvd _), character_one, map_one, mul_one]
  inv_mul_cancel ψ := by
    refine eq_of_changeLevel_eq (L := ψ.level) (level_mul_dvd dvd_rfl dvd_rfl) (one_dvd _) ?_
    rw [changeLevel_character_mul (ψ := ψ⁻¹) (ψ' := ψ) dvd_rfl dvd_rfl, character_inv,
      character_one, map_inv, inv_mul_cancel, map_one]
  mul_comm ψ ψ' := by
    have h := dvd_mul_right (ψ.level : ℕ) ψ'.level
    have h' := dvd_mul_left (ψ'.level : ℕ) ψ.level
    refine eq_of_changeLevel_eq (level_mul_dvd h h') (level_mul_dvd h' h) ?_
    rw [changeLevel_character_mul h h', changeLevel_character_mul h' h]
    exact mul_comm _ _

/-! ### The Galois action -/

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

/-- **The Galois action on primitive characters** is an action by group automorphisms. -/
noncomputable instance instMulDistribMulActionAlgEquivAlgebraicClosure :
    MulDistribMulAction (algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ)
      PrimitiveDirichletCharacter where
  one_smul ψ := by
    refine eq_of_changeLevel_eq (L := ψ.level) dvd_rfl dvd_rfl ?_
    rw [character_smul, one_smul]
  mul_smul σ τ ψ := by
    refine eq_of_changeLevel_eq (L := ψ.level) dvd_rfl dvd_rfl ?_
    rw [character_smul, character_smul, character_smul, mul_smul]
  smul_one σ := by
    rw [← character_eq_one_iff, character_smul, character_one, smul_one]
  smul_mul σ ψ ψ' := by
    have h := dvd_mul_right (ψ.level : ℕ) ψ'.level
    have h' := dvd_mul_left (ψ'.level : ℕ) ψ.level
    refine eq_of_changeLevel_eq (ψ := σ • (ψ * ψ')) (level_mul_dvd h h') (level_mul_dvd h h') ?_
    rw [changeLevel_character_mul (ψ := σ • ψ) (ψ' := σ • ψ') h h', character_smul,
      character_smul, character_smul, changeLevel_smul, changeLevel_smul, changeLevel_smul,
      changeLevel_character_mul h h', smul_mul']

end TauCeti.PrimitiveDirichletCharacter
