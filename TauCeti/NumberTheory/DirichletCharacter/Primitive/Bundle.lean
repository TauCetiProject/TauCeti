/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Nat.GCD
public import TauCeti.NumberTheory.DirichletCharacter.Primitive
import Mathlib.NumberTheory.MulChar.Duality

/-!
# Primitive Dirichlet characters bundled with their conductor

One Dirichlet character can be presented at every multiple of its conductor. The structure
`TauCeti.PrimitiveDirichletCharacter` bundles a primitive complex Dirichlet character with its
level, which is then its conductor, so that a bundle cannot carry a second level: the principal
character modulo `6` and the character modulo `1` have the same bundle `1`. It is the Dirichlet
counterpart of `TauCeti.LFunctions.PrimitiveRayClassCharacter`, built on Mathlib's
`DirichletCharacter` so that the L-function of a bundle `ψ` is Mathlib's
`ψ.character.LFunction`.

The bundles form a commutative group. The product of `ψ` and `ψ'` is the bundle of the product of
their characters at the common modulus `lcm(cond ψ, cond ψ')` (`DirichletCharacter.mul`), that is,
the primitive character inducing it, and the inverse is the inverse character. This is the group of
Dirichlet characters, two characters being identified when they agree at a common level; its
product can be read at any common multiple of the levels
(`TauCeti.PrimitiveDirichletCharacter.changeLevel_character_mul`).

## Main definitions

* `TauCeti.PrimitiveDirichletCharacter`: a level in `ℕ+`, a character of that level and a proof
  that it is primitive.
* `TauCeti.PrimitiveDirichletCharacter.of`: the bundle of a character `χ` of nonzero level, with
  level `χ.conductor` and character `χ.primitiveCharacter`.
* The bundle `1`, of level `1`, and the inverse `ψ⁻¹`, at the same level.
* `TauCeti.PrimitiveDirichletCharacter.instCommGroup`: the group of primitive Dirichlet
  characters.
* `TauCeti.PrimitiveDirichletCharacter.ofMonoidHom`: at a fixed level `N`, `of` as a group
  homomorphism from the Dirichlet characters modulo `N`.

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
  `TauCeti.PrimitiveDirichletCharacter.of_mul`, `TauCeti.PrimitiveDirichletCharacter.of_zpow`: at
  a fixed level `of` is an injective group homomorphism.
* `TauCeti.PrimitiveDirichletCharacter.orderOf_of`,
  `TauCeti.PrimitiveDirichletCharacter.orderOf_character`: a bundle has the order of its character.
* `TauCeti.PrimitiveDirichletCharacter.isOfFinOrder`,
  `TauCeti.PrimitiveDirichletCharacter.instNeZeroOrderOf`: every primitive character has finite,
  hence nonzero, order.
* `TauCeti.PrimitiveDirichletCharacter.of_changeLevel_mul_changeLevel`: the bundle of a product of
  characters, read at any common multiple of their levels, is the product of their bundles.
* `TauCeti.PrimitiveDirichletCharacter.changeLevel_character_mul`: at a common multiple of the
  levels, the character of `ψψ'` is the product of the characters of `ψ` and `ψ'`.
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

/-! ### The group of primitive characters -/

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
    (h' : (ψ'.level : ℕ) ∣ L) : ((ψ * ψ').level : ℕ) ∣ L := by
  rw [mul_def]
  exact (level_of_dvd _).trans (Nat.lcm_dvd h h')

/-- **Products of bundles, read at a common multiple of the levels**: there the character of
`ψψ'` is the product of the characters of `ψ` and `ψ'`. -/
theorem changeLevel_character_mul {ψ ψ' : PrimitiveDirichletCharacter} (h : (ψ.level : ℕ) ∣ L)
    (h' : (ψ'.level : ℕ) ∣ L) :
    changeLevel (level_mul_dvd h h') (ψ * ψ').character =
      changeLevel h ψ.character * changeLevel h' ψ'.character := by
  -- at the least common multiple of the levels, the character of `ψψ'` is the product of the
  -- characters; `κ` stands for `ψψ'`, so that `mul_def` can be substituted in the level
  have hlcm (κ : PrimitiveDirichletCharacter) (hκ : κ = of (ψ.character.mul ψ'.character))
      (h₀ : (κ.level : ℕ) ∣ (ψ.level : ℕ).lcm ψ'.level) :
      changeLevel h₀ κ.character = ψ.character.mul ψ'.character := by
    subst hκ
    exact changeLevel_character_of _
  have h₀ : ((ψ * ψ').level : ℕ) ∣ (ψ.level : ℕ).lcm ψ'.level := level_mul_dvd
    (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)
  rw [changeLevel_trans _ h₀ (Nat.lcm_dvd h h'), hlcm _ (mul_def ψ ψ') h₀, DirichletCharacter.mul,
    map_mul, ← changeLevel_trans, ← changeLevel_trans]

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

variable (N) in
/-- **The bundle map at a fixed level**, as a homomorphism from the Dirichlet characters modulo
`N` to the group of primitive Dirichlet characters. It is injective (`of_injective`). -/
noncomputable def ofMonoidHom [NeZero N] : DirichletCharacter ℂ N →* PrimitiveDirichletCharacter :=
  MonoidHom.mk' of of_mul

/-- `ofMonoidHom N` sends a character to its bundle. -/
@[simp]
theorem ofMonoidHom_apply [NeZero N] (χ : DirichletCharacter ℂ N) : ofMonoidHom N χ = of χ :=
  (rfl)

/-- At a fixed level, the bundle of a power of a character is the power of its bundle. -/
@[simp]
theorem of_pow [NeZero N] (χ : DirichletCharacter ℂ N) (n : ℕ) : of (χ ^ n) = of χ ^ n :=
  map_pow (ofMonoidHom N) χ n

/-- At a fixed level, the bundle of an integer power of a character is the power of its
bundle. -/
@[simp]
theorem of_zpow [NeZero N] (χ : DirichletCharacter ℂ N) (l : ℤ) : of (χ ^ l) = of χ ^ l :=
  map_zpow (ofMonoidHom N) χ l

/-- At a fixed level, the bundle of a character has the order of the character. -/
@[simp]
theorem orderOf_of [NeZero N] (χ : DirichletCharacter ℂ N) : orderOf (of χ) = orderOf χ :=
  orderOf_injective (ofMonoidHom N) of_injective χ

/-- A primitive character has the order of its character. -/
@[simp]
theorem orderOf_character (ψ : PrimitiveDirichletCharacter) : orderOf ψ.character = orderOf ψ := by
  rw [← orderOf_of, of_character]

/-- Every primitive character has finite order, the order of its character. -/
theorem isOfFinOrder (ψ : PrimitiveDirichletCharacter) : IsOfFinOrder ψ := by
  rw [← orderOf_pos_iff, ← orderOf_character]
  exact orderOf_pos ψ.character

/-- The order of a primitive character is nonzero, so exponents modulo it form a finite ring. -/
instance instNeZeroOrderOf (ψ : PrimitiveDirichletCharacter) : NeZero (orderOf ψ) :=
  ⟨ψ.isOfFinOrder.orderOf_pos.ne'⟩

end PrimitiveDirichletCharacter

end TauCeti
