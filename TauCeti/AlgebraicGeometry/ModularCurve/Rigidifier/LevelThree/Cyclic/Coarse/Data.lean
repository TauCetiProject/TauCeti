/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.CoarseModuli.Basic
public import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.LevelThree.Cyclic.Coarse.Points

/-!
# Coarse moduli data for cyclic subgroups

The quotient of the marked parameter scheme gives explicit coarse moduli data for
`Γ₀(N)`. This lets morphisms of moduli problems act on the invariant quotient.
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry.ModuliProblem

variable {B : Scheme.{u}} {N : ℕ}

/-- The coarse cyclic moduli scheme classified by the quotient by changes of markings.
The scheme and its classifying map reduce to the explicit quotient and its family map. -/
noncomputable abbrev gammaZeroCoarseModuliData
    (h₃ : ∀ b : B, (3 : B.residueField b) ≠ 0) (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    CoarseModuliData (gammaZero B N) where
  M := cyclicInvariantQuotient B N
  structureMap := cyclicInvariantStructureMap B N
  classify _ a := toCyclicInvariantQuotient h₃ hN a
  classify_over _ a := toCyclicInvariantQuotient_structureMap h₃ hN a
  classify_natural := toCyclicInvariantQuotient_map h₃ hN
  universal _ g hg := existsUnique_toCyclicInvariantQuotient_desc h₃ hN g
    (fun f a ↦ (hg f a).symm)
  surjective_algClosed _ _ _ p :=
    ⟨_, exists_cyclicPair_toCyclicInvariantQuotient_eq h₃ hN p⟩
  injective_algClosed _ _ _ _ _ _ a c :=
    (toCyclicInvariantQuotient_eq_iff_exists_iso h₃ hN a c).mp

end TauCeti.AlgebraicGeometry.ModuliProblem
