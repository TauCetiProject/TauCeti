/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.AutomorphyFactor.Comap

/-!
# Changing the coefficient monoid of an automorphy factor

A homomorphism of coefficient monoids sends an automorphy factor to an automorphy factor.
This commutes with change of frame and pull-back. In particular, inversion as a homomorphism
to the opposite group lets one use noncommutative right cocycles with the existing section API.
-/

public section

namespace TauCeti.AutomorphicBundles.AutomorphyFactor

variable {G X H H' H'' : Type*} [Monoid G] [MulAction G X]
  [Monoid H] [Monoid H'] [Monoid H'']

/-- Apply a homomorphism to the values of an automorphy factor. -/
def map (J : AutomorphyFactor G X H) (φ : H →* H') : AutomorphyFactor G X H' where
  toFun g x := φ (J g x)
  map_one' x := by simp
  map_mul' g h x := by simp

@[simp]
theorem map_apply (J : AutomorphyFactor G X H) (φ : H →* H') (g : G) (x : X) :
    J.map φ g x = φ (J g x) := (rfl)

@[simp]
theorem map_id (J : AutomorphyFactor G X H) : J.map (MonoidHom.id H) = J := by
  ext; simp

@[simp]
theorem map_map (J : AutomorphyFactor G X H) (φ : H →* H') (ψ : H' →* H'') :
    (J.map φ).map ψ = J.map (ψ.comp φ) := by
  ext; simp

@[simp]
theorem one_map (φ : H →* H') : (1 : AutomorphyFactor G X H).map φ = 1 := by
  ext; simp

/-- Applying a coefficient homomorphism commutes with pull-back. -/
@[simp]
theorem map_comap {G' X' : Type*} [Monoid G'] [MulAction G' X'] (J : AutomorphyFactor G' X' H)
    (ρ : G →* G') (F : X → X') (hF : ∀ g x, F (g • x) = ρ g • F x) (φ : H →* H') :
    (J.comap ρ F hF).map φ = (J.map φ).comap ρ F hF :=
  ext fun _ _ ↦ by simp

section Group

variable {C D : Type*} [Group C] [Group D]

/-- Applying a homomorphism to a factor also applies it to its frame changes. -/
@[simp]
theorem map_changeFrame (J : AutomorphyFactor G X C) (φ : C →* D) (b : X → C) :
    (J.changeFrame b).map φ = (J.map φ).changeFrame (φ ∘ b) := by
  ext; simp

end Group

end TauCeti.AutomorphicBundles.AutomorphyFactor
