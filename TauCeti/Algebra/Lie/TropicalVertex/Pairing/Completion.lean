/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.TropicalVertex.Pairing.Map
public import TauCeti.Algebra.Lie.Graded.CompletedBCHGroup

/-!
# Completed BCH maps of tropical pairings

A tropical pairing over a rational algebra induces a group homomorphism on the completed
BCH groups of logarithmic fields. The target projection at order `k` uses the source
projection at the pairing's cutoff modulus at `k`.

Adapted from [Mei](https://github.com/yuma-mizuno-lean/Mei),
`Mei/Algebra/Lie/Logarithmic/Pairing/Completion.lean` at commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original notice: Copyright (c) 2026 Mei contributors. All rights reserved. Authors: Codex.
-/

public section

noncomputable section

universe u v w

namespace TauCeti.TropicalVertex

/-- Logarithmic fields over a rational algebra inherit the rational Lie algebra structure by
restriction of scalars. Open the `TauCeti.TropicalVertex` scope to use it. -/
scoped instance instLieAlgebraRat {R Γ Λ : Type*} [CommRing R] [Algebra ℚ R]
    [AddCommMonoid Γ] [AddCommMonoid Λ] (d : PositiveDegrees Γ) (ρ : Γ →+ Λ) :
    LieAlgebra ℚ (tropicalVertexLieAlgebra R d ρ) :=
  LieAlgebra.restrictScalars ℚ R (tropicalVertexLieAlgebra R d ρ)

end TauCeti.TropicalVertex

namespace TauCeti.TropicalPairing

open TropicalVertex
open scoped TropicalVertex

variable {R : Type u} {Γ Γ' : Type v} {Λ Λ' : Type w} [CommRing R] [Algebra ℚ R]
  [AddCommMonoid Γ] [AddCommMonoid Λ] [AddCommMonoid Γ'] [AddCommMonoid Λ']
  [DecidableEq Γ] [DecidableEq Γ']
  {d : PositiveDegrees Γ} {e : PositiveDegrees Γ'} {ρ : Γ →+ Λ} {ρ' : Γ' →+ Λ'}
  {U : Submodule R (Λ →+ R)} (P : TropicalPairing d e ρ ρ' U)

/-- The map of completed BCH groups induced by the pairing's degree and character maps. -/
def completedMap :
    d.completedBCHGroup (restrictedGrading d ρ U) →*
      e.completedBCHGroup (grading (R := R) e ρ') :=
  P.gradedLieHom.completedMap

/-- At each target order, the map is computed by the finite BCH map from the source order
given by the cutoff modulus. -/
theorem projection_completedMap (k : ℕ) (g : d.completedBCHGroup (restrictedGrading d ρ U)) :
    CompletedGroup.projection k (P.completedMap g) =
      BCHGroup.map ((P.gradedLieHom.truncatedMap k le_rfl).restrictScalars ℚ)
        (CompletedGroup.projection (P.degreeMap.modulus k) g) :=
  P.gradedLieHom.projection_completedMap k g

/-- The completed map sends the exponential of a field to the exponential of its image. -/
@[simp]
theorem completedMap_expToCompletion (x : characterSubalgebra d ρ U) :
    P.completedMap (d.expToCompletion (restrictedGrading d ρ U) x) =
      e.expToCompletion (grading e ρ') (P.gradedLieHom x) :=
  P.gradedLieHom.completedMap_expToCompletion x

end TauCeti.TropicalPairing
