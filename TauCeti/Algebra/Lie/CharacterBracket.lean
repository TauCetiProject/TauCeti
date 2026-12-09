/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Algebra.GroupWithZero.Action.Hom
public import Mathlib.Algebra.Module.NatInt

/-!
# Bracket characters of logarithmic fields

The character of a bracket is obtained by evaluating each input character on the other
field's tangent direction. This is the logarithmic bracket in Mandel,
*Scattering diagrams, theta functions, and refined tropical curve counts*, Example 2.1(i).
For integral characters it gives the contracted normal of a bracket of directed walls.

Adapted from `Mei/Geometry/ScatteringDiagram/WallSpace/Basic.lean` at commit
`7f1e4c7714fb020473694755ad8748c8f15d0e7f` (Apache 2.0).
-/

public section

namespace TauCeti

variable {Γ Λ : Type*} [AddCommMonoid Γ] [AddCommMonoid Λ]

/-- The bracket character contracts each character against the other degree's tangent vector. -/
def bracketCharacter {R : Type*} [CommRing R] (ρ : Γ →+ Λ) (n n' : Γ)
    (m m' : Λ →+ R) : Λ →+ R :=
  m (ρ n') • m' - m' (ρ n) • m

/-- The bracket character is the difference of the two scaled input characters. -/
theorem bracketCharacter_def {R : Type*} [CommRing R] (ρ : Γ →+ Λ) (n n' : Γ)
    (m m' : Λ →+ R) :
    bracketCharacter ρ n n' m m' = m (ρ n') • m' - m' (ρ n) • m := (rfl)

/-- Evaluate the bracket character on a tangent vector. -/
@[simp]
theorem bracketCharacter_apply {R : Type*} [CommRing R] (ρ : Γ →+ Λ) (n n' : Γ)
    (m m' : Λ →+ R) (v : Λ) :
    bracketCharacter ρ n n' m m' v = m (ρ n') * m' v - m' (ρ n) * m v := (rfl)

/-- Casting integral characters to the coefficient ring commutes with the bracket character. -/
theorem bracketCharacter_intCast (R : Type*) [CommRing R] (ρ : Γ →+ Λ) (n n' : Γ)
    (m m' : Λ →+ ℤ) :
    bracketCharacter ρ n n' ((Int.castAddHom R).comp m) ((Int.castAddHom R).comp m') =
      (Int.castAddHom R).comp (bracketCharacter ρ n n' m m') := by
  ext v
  simp

end TauCeti
