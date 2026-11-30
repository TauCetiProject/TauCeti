/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.Primitive.Bundle
public import TauCeti.NumberTheory.DirichletCharacter.Quadratic.LegendreTwist

/-!
# Primitive sources of Legendre twists

The primitive source of a twisted character is insensitive to the level at which the
base character is presented. In particular a twist formed by multiplying at a common
level has the same primitive source as the twist formed at the product level.
-/

public section

namespace TauCeti.PrimitiveDirichletCharacter

open DirichletCharacter

variable {N p : ℕ} [NeZero N] [Fact p.Prime]

/-- Passing to the primitive source of the base character before twisting does not change
the primitive source of the twist. -/
@[simp]
theorem of_legendreTwist_character_of (χ : DirichletCharacter ℂ N) :
    of ((of χ).character.legendreTwist p) = of (χ.legendreTwist p) := by
  have h := of_changeLevel (Nat.mul_dvd_mul_right (level_of_dvd χ) p)
    ((of χ).character.legendreTwist p)
  rw [← legendreTwist_changeLevel (level_of_dvd χ), changeLevel_character_of] at h
  exact h.symm

/-- Twisting at the current level by a lifted Legendre character gives the same primitive
source as the twist at the product level, even when the levels are not coprime. -/
theorem of_mul_changeLevel_quadraticChar (χ : DirichletCharacter ℂ N) (hp : p ∣ N) :
    of (χ * changeLevel hp ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ))) =
      of (χ.legendreTwist p) := by
  rw [← of_changeLevel (dvd_mul_right N p), map_mul, ← changeLevel_trans, legendreTwist_def]

end TauCeti.PrimitiveDirichletCharacter
