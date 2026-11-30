/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.Primitive

/-!
# Primitive Dirichlet characters bundled with their conductor

One Dirichlet character can be presented at every multiple of its conductor. The structure
`TauCeti.PrimitiveDirichletCharacter` bundles a primitive complex Dirichlet character with its
level, which is then its conductor, so that a bundle cannot carry a second level: the principal
character modulo `6` and the character modulo `1` have the same bundle `1`. It is the Dirichlet
counterpart of `TauCeti.LFunctions.PrimitiveRayClassCharacter`, built on Mathlib's
`DirichletCharacter` so that the L-function of a bundle `ψ` is Mathlib's
`ψ.character.LFunction`.

## Main definitions

* `TauCeti.PrimitiveDirichletCharacter`: a level in `ℕ+`, a character of that level and a proof
  that it is primitive.
* `TauCeti.PrimitiveDirichletCharacter.of`: the bundle of a character `χ` of nonzero level, with
  level `χ.conductor` and character `χ.primitiveCharacter`.
* The bundle `1`, of level `1`, and the inverse `ψ⁻¹`, at the same level.

## Main results

* `TauCeti.PrimitiveDirichletCharacter.changeLevel_character_inj`,
  `TauCeti.PrimitiveDirichletCharacter.eq_iff_changeLevel_mul`: two bundles are equal exactly when
  their characters agree after lifting to a common level, for instance the product of the levels.
* `TauCeti.PrimitiveDirichletCharacter.of_eq_iff`: `of χ = ψ` exactly when `χ` is the lift of
  `ψ.character`.
* `TauCeti.PrimitiveDirichletCharacter.of_character`,
  `TauCeti.PrimitiveDirichletCharacter.of_changeLevel`,
  `TauCeti.PrimitiveDirichletCharacter.of_one`, `TauCeti.PrimitiveDirichletCharacter.of_inv`: the
  bundle of the character of a bundle, of a lift, of a principal character and of an inverse.
* `TauCeti.PrimitiveDirichletCharacter.of_injective`,
  `TauCeti.PrimitiveDirichletCharacter.of_zpow`: at a fixed level `of` is injective, and the bundle
  of a power depends only on the bundle of the base.
* `TauCeti.PrimitiveDirichletCharacter.of_eq_one_iff`,
  `TauCeti.PrimitiveDirichletCharacter.of_ofUnitHom_comp_eq_one_iff`: the bundle of a character,
  or of its pullback along a surjection, is trivial exactly when the character is.
-/

public section

open DirichletCharacter

namespace TauCeti

/-- **A primitive Dirichlet character bundled with its conductor.** One Dirichlet character can be
presented at every multiple of its conductor; on this carrier the level is the conductor of the
character, so it cannot record a second level. -/
structure PrimitiveDirichletCharacter where
  /-- The level, which is the conductor of the character. -/
  level : ℕ+
  /-- The character, presented at its conductor. -/
  character : DirichletCharacter ℂ level
  /-- The character is primitive. -/
  isPrimitive : character.IsPrimitive

namespace PrimitiveDirichletCharacter

variable {N M L : ℕ}

/-- The level of a bundle is the conductor of its character. -/
@[simp]
theorem conductor_character (ψ : PrimitiveDirichletCharacter) :
    ψ.character.conductor = ψ.level :=
  ψ.isPrimitive

/-- Two bundles whose characters have the same lift to a common nonzero level are equal. -/
theorem eq_of_changeLevel_eq [NeZero L] {ψ ψ' : PrimitiveDirichletCharacter}
    (h : (ψ.level : ℕ) ∣ L) (h' : (ψ'.level : ℕ) ∣ L)
    (hψ : changeLevel h ψ.character = changeLevel h' ψ'.character) : ψ = ψ' := by
  obtain ⟨n, χ, hχ⟩ := ψ
  obtain ⟨n', χ', hχ'⟩ := ψ'
  obtain ⟨hn, hχeq⟩ := (hχ.changeLevel_eq_changeLevel_iff hχ' h h').1 hψ
  obtain rfl : n = n' := PNat.eq hn
  obtain rfl : χ = χ' := hχeq
  rfl

/-- Two bundles are equal exactly when their characters have the same lift to a common nonzero
level. -/
theorem changeLevel_character_inj [NeZero L] {ψ ψ' : PrimitiveDirichletCharacter}
    (h : (ψ.level : ℕ) ∣ L) (h' : (ψ'.level : ℕ) ∣ L) :
    changeLevel h ψ.character = changeLevel h' ψ'.character ↔ ψ = ψ' := by
  refine ⟨eq_of_changeLevel_eq h h', ?_⟩
  rintro rfl
  rfl

/-- Two bundles are equal exactly when their characters agree after lifting both to the product
of the levels. -/
theorem eq_iff_changeLevel_mul {ψ ψ' : PrimitiveDirichletCharacter} :
    ψ = ψ' ↔ changeLevel (dvd_mul_right (ψ.level : ℕ) ψ'.level) ψ.character =
      changeLevel (dvd_mul_left (ψ'.level : ℕ) ψ.level) ψ'.character :=
  (changeLevel_character_inj _ _).symm

/-- The bundle of a Dirichlet character of nonzero level: its primitive character, at its
conductor. -/
noncomputable def of [NeZero N] (χ : DirichletCharacter ℂ N) : PrimitiveDirichletCharacter :=
  ⟨⟨χ.conductor, Nat.pos_of_ne_zero χ.conductor_ne_zero⟩, χ.primitiveCharacter,
    χ.primitiveCharacter_isPrimitive⟩

/-- The bundle of `χ` unfolded: the primitive character of `χ`, at the conductor of `χ`. Rewriting
with this exposes `χ.primitiveCharacter` as the character of the bundle. -/
theorem of_def [NeZero N] (χ : DirichletCharacter ℂ N) :
    of χ = ⟨⟨χ.conductor, Nat.pos_of_ne_zero χ.conductor_ne_zero⟩, χ.primitiveCharacter,
      χ.primitiveCharacter_isPrimitive⟩ :=
  (rfl)

/-- The level of the bundle of `χ` is the conductor of `χ`. -/
@[simp]
theorem level_of [NeZero N] (χ : DirichletCharacter ℂ N) : ((of χ).level : ℕ) = χ.conductor :=
  (rfl)

/-- Evaluation of the bundled character on a natural number agrees with evaluation of the
primitive character inducing the input character. -/
@[simp] theorem character_of_apply_natCast [NeZero N] (χ : DirichletCharacter ℂ N) (n : ℕ) :
    (of χ).character n = χ.primitiveCharacter (n : ZMod χ.conductor) :=
  (rfl)

/-- The level of the bundle of a character divides the level at which the character is
presented. -/
theorem level_of_dvd [NeZero N] (χ : DirichletCharacter ℂ N) : ((of χ).level : ℕ) ∣ N :=
  χ.conductor_dvd_level

/-- A Dirichlet character is the lift of the character of its bundle. -/
@[simp]
theorem changeLevel_character_of [NeZero N] (χ : DirichletCharacter ℂ N) :
    changeLevel (level_of_dvd χ) (of χ).character = χ :=
  χ.changeLevel_primitiveCharacter

/-- The bundle of `χ` is `ψ` exactly when `χ` is the lift of the character of `ψ`. -/
theorem of_eq_iff [NeZero N] {χ : DirichletCharacter ℂ N} {ψ : PrimitiveDirichletCharacter} :
    of χ = ψ ↔ ∃ h : (ψ.level : ℕ) ∣ N, changeLevel h ψ.character = χ := by
  refine ⟨?_, fun ⟨h, hψ⟩ => eq_of_changeLevel_eq (level_of_dvd χ) h ?_⟩
  · rintro rfl
    exact ⟨level_of_dvd χ, changeLevel_character_of χ⟩
  · rw [changeLevel_character_of, hψ]

/-- At a fixed level, different characters have different bundles. -/
theorem of_injective [NeZero N] : Function.Injective (of (N := N)) := fun χ χ' h ↦ by
  obtain ⟨_, hχ'⟩ := of_eq_iff.mp h
  exact hχ'.symm.trans (changeLevel_character_of χ')

/-- The bundle of the character of a bundle is that bundle. -/
@[simp]
theorem of_character (ψ : PrimitiveDirichletCharacter) : of ψ.character = ψ :=
  of_eq_iff.2 ⟨dvd_rfl, changeLevel_self _⟩

/-- **The bundle does not depend on the presentation**: a character and its lift to a multiple of
its level have the same bundle. -/
@[simp]
theorem of_changeLevel [NeZero N] (h : M ∣ N) (χ : DirichletCharacter ℂ M) :
    of (changeLevel h χ) =
      haveI : NeZero M := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne N) h⟩
      of χ := by
  have : NeZero M := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne N) h⟩
  exact of_eq_iff.2 ⟨(level_of_dvd χ).trans h, by
    rw [changeLevel_trans _ (level_of_dvd χ) h, changeLevel_character_of]⟩

/-- The bundle of an integer power of `χ` is the bundle of the same power of the character of
the bundle of `χ`. -/
theorem of_zpow [NeZero N] (χ : DirichletCharacter ℂ N) (l : ℤ) :
    of (χ ^ l) = of ((of χ).character ^ l) := by
  rw [← of_changeLevel (level_of_dvd χ), map_zpow, changeLevel_character_of]

/-- The trivial bundle: the character modulo `1`. -/
noncomputable instance : One PrimitiveDirichletCharacter :=
  ⟨⟨1, 1, isPrimitive_one_level_one⟩⟩

/-- The trivial bundle has level `1`. -/
@[simp]
theorem level_one : (1 : PrimitiveDirichletCharacter).level = 1 :=
  (rfl)

/-- The character of the trivial bundle is the character modulo `1`. -/
@[simp]
theorem character_one : (1 : PrimitiveDirichletCharacter).character = 1 :=
  (rfl)

/-- The character of the trivial bundle takes the value `1` at every natural number. -/
theorem character_one_apply (n : ℕ) : (1 : PrimitiveDirichletCharacter).character n = 1 := by
  rw [character_one]
  exact MulChar.one_apply (isUnit_of_subsingleton (n : ZMod 1))

/-- The principal character of every nonzero level has the trivial bundle. -/
@[simp]
theorem of_one [NeZero N] : of (1 : DirichletCharacter ℂ N) = 1 :=
  of_eq_iff.2 ⟨one_dvd N, changeLevel_one _⟩

/-- The bundle of a character is trivial exactly when the character is principal. -/
@[simp]
theorem of_eq_one_iff [NeZero N] {χ : DirichletCharacter ℂ N} : of χ = 1 ↔ χ = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ of_one⟩
  obtain ⟨hd, hχ⟩ := of_eq_iff.1 h
  rw [← hχ, character_one, changeLevel_one]

/-- The bundle of the pullback of a character `χ` along a surjection `f` onto its domain is
trivial exactly when `χ` is. -/
theorem of_ofUnitHom_comp_eq_one_iff [NeZero N] {G : Type*} [MulOneClass G]
    {f : (ZMod N)ˣ →* G} (hf : Function.Surjective f) {χ : G →* ℂˣ} :
    of (MulChar.ofUnitHom (χ.comp f)) = 1 ↔ χ = 1 := by
  rw [of_eq_one_iff, MulChar.ofUnitHom_eq, ← MulChar.equivToUnitHom_symm_one,
    Equiv.apply_eq_iff_eq, ← MonoidHom.one_comp f, MonoidHom.cancel_right hf]

/-- A bundle is trivial exactly when its character is the principal character of its level. -/
theorem character_eq_one_iff (ψ : PrimitiveDirichletCharacter) : ψ.character = 1 ↔ ψ = 1 :=
  ⟨fun h ↦ by rw [← of_character ψ, h, of_one], by rintro rfl; rfl⟩

/-- The inverse of a bundle: the inverse character, primitive at the same level. -/
noncomputable instance : Inv PrimitiveDirichletCharacter :=
  ⟨fun ψ => ⟨ψ.level, ψ.character⁻¹, ψ.isPrimitive.inv⟩⟩

/-- The inverse of a bundle has the same level. -/
@[simp]
theorem level_inv (ψ : PrimitiveDirichletCharacter) : ψ⁻¹.level = ψ.level :=
  (rfl)

/-- The character of the inverse of a bundle is the inverse of its character. -/
@[simp]
theorem character_inv (ψ : PrimitiveDirichletCharacter) : ψ⁻¹.character = ψ.character⁻¹ :=
  (rfl)

/-- The bundle of the inverse of a character is the inverse of its bundle. -/
@[simp]
theorem of_inv [NeZero N] (χ : DirichletCharacter ℂ N) : of χ⁻¹ = (of χ)⁻¹ :=
  of_eq_iff.2 ⟨level_of_dvd χ, by rw [character_inv, map_inv, changeLevel_character_of]⟩

/-- Inversion of bundles is an involution. -/
noncomputable instance : InvolutiveInv PrimitiveDirichletCharacter where
  inv_inv ψ := by rw [← of_character ψ, ← of_inv, ← of_inv, inv_inv]

/-- The trivial bundle is its own inverse. -/
@[simp]
theorem inv_one : (1 : PrimitiveDirichletCharacter)⁻¹ = 1 := by
  rw [← of_one (N := 1), ← of_inv, _root_.inv_one]

end PrimitiveDirichletCharacter

end TauCeti
