/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.Primitive.Bundle
public import TauCeti.NumberTheory.DirichletCharacter.Quadratic.LegendreTwist
public import Mathlib.Data.Nat.MaxPrimeFac
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import TauCeti.NumberTheory.DirichletCharacter.Conductor
import TauCeti.NumberTheory.DirichletCharacter.Quadratic

/-!
# Primitive Legendre twists

Twisting a primitive character by the Legendre character of a coprime odd prime gives a
primitive character at the product level. The twist prime can be read from the conductor
alone if it is larger than every prime factor of the original conductor.
-/

public section

namespace DirichletCharacter

/-- The Legendre twist of a primitive character by a coprime odd prime is primitive. -/
theorem IsPrimitive.legendreTwist {N p : ℕ} [Fact p.Prime]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (hp : p ≠ 2) (hc : N.Coprime p) :
    (χ.legendreTwist p).IsPrimitive := by
  have hp' := (Fact.out : p.Prime)
  have : NeZero N := ⟨fun h ↦ hp'.ne_one (by simpa [h] using hc)⟩
  have : NeZero (N * p) := ⟨mul_ne_zero (NeZero.ne N) hp'.ne_zero⟩
  have hχ' : (χ.changeLevel (dvd_mul_right N p)).conductor = N := by
    rw [conductor_changeLevel, (isPrimitive_def χ).mp hχ]
  have hquad := conductor_changeLevel_quadraticChar (R := ℂ) (by norm_num) hp (dvd_mul_left p N)
  rw [isPrimitive_def, legendreTwist_def, conductor_mul_of_coprime (by rwa [hχ', hquad]), hχ',
    hquad]

end DirichletCharacter

namespace TauCeti.PrimitiveDirichletCharacter

/-- The primitive twist of `ξ` by the Legendre character at an odd prime `p` coprime to its
conductor. Its level is the product of the two conductors. -/
noncomputable def legendreTwist (ξ : PrimitiveDirichletCharacter) (p : ℕ) [Fact p.Prime]
    (hp : p ≠ 2) (hc : (ξ.level : ℕ).Coprime p) : PrimitiveDirichletCharacter :=
  ⟨⟨(ξ.level : ℕ) * p, Nat.mul_pos ξ.level.pos (Fact.out : p.Prime).pos⟩,
    ξ.character.legendreTwist p,
    ξ.isPrimitive.legendreTwist hp hc⟩

/-- The conductor of the bundled Legendre twist is the product of the original conductor
and the twist prime. -/
@[simp] theorem level_legendreTwist (ξ : PrimitiveDirichletCharacter) (p : ℕ) [Fact p.Prime]
    (hp : p ≠ 2) (hc : (ξ.level : ℕ).Coprime p) :
    ((ξ.legendreTwist p hp hc).level : ℕ) = (ξ.level : ℕ) * p :=
  (rfl)

/-- The bundled Legendre twist is the bundle of the unbundled Legendre twist of its base
character. -/
theorem legendreTwist_eq_of (ξ : PrimitiveDirichletCharacter) (p : ℕ) [Fact p.Prime]
    (hp : p ≠ 2) (hc : (ξ.level : ℕ).Coprime p) :
    ξ.legendreTwist p hp hc = of (ξ.character.legendreTwist p) :=
  (of_character _).symm

/-- The L-function of the bundled Legendre twist is that of the unbundled Legendre twist of its
base character. -/
@[simp] theorem LFunction_character_legendreTwist (ξ : PrimitiveDirichletCharacter) (p : ℕ)
    [Fact p.Prime] (hp : p ≠ 2) (hc : (ξ.level : ℕ).Coprime p) :
    (ξ.legendreTwist p hp hc).character.LFunction = (ξ.character.legendreTwist p).LFunction :=
  (rfl)

/-- On natural numbers the bundled twist multiplies the original value by the Legendre symbol. -/
@[simp] theorem character_legendreTwist_apply_natCast (ξ : PrimitiveDirichletCharacter) (p : ℕ)
    [Fact p.Prime] (hp : p ≠ 2) (hc : (ξ.level : ℕ).Coprime p) (n : ℕ) :
    (ξ.legendreTwist p hp hc).character n = ξ.character n * legendreSym p n :=
  ξ.character.legendreTwist_apply_natCast p n

/-- The Legendre twist by a prime at least as large as every prime factor of the original
conductor has that prime as the greatest prime factor of its conductor. -/
theorem maxPrimeFac_level_legendreTwist (ξ : PrimitiveDirichletCharacter) (p : ℕ) [Fact p.Prime]
    (hp : p ≠ 2) (hc : (ξ.level : ℕ).Coprime p) (hmax : (ξ.level : ℕ).maxPrimeFac ≤ p) :
    ((ξ.legendreTwist p hp hc).level : ℕ).maxPrimeFac = p := by
  have hp' := (Fact.out : p.Prime)
  rw [level_legendreTwist, Nat.maxPrimeFac_mul ξ.level.ne_zero hp'.ne_zero,
    hp'.maxPrimeFac_eq_self, max_eq_right hmax]

end TauCeti.PrimitiveDirichletCharacter
