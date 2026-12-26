/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.LevelThree.Cyclic.InvariantQuotient
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Normal
public import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Glued.Normal

/-!
# Normality of the coarse cyclic moduli scheme

When N is invertible on the universal level-three base, the marked parameter is smooth over B.
If B is locally Noetherian and normal, so is the marked parameter. Normality of the coarse
curve follows from normality of glued finite group quotients.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics
  Studies 108, Princeton University Press, 1985, §8.1.2.
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry.ModuliProblem

variable (B : Scheme.{u}) (N : ℕ)

/-- The quotient is normal over a locally Noetherian normal base when N is invertible
on the universal level-three base. -/
theorem isNormalScheme_cyclicInvariantQuotient [IsLocallyNoetherian B] [IsNormalScheme B]
    (hN : ∀ x : (EllObj.universalLevelThree B).base,
      (N : (EllObj.universalLevelThree B).base.residueField x) ≠ 0) :
    IsNormalScheme (cyclicInvariantQuotient B N) := by
  let V := gammaOneLevelThreeFamily B N
  have : SmoothOfRelativeDimension 1 V.structureMap :=
    smoothOfRelativeDimension_gammaOneLevelThreeFamily_structureMap B N hN
  have : Smooth V.structureMap := SmoothOfRelativeDimension.smooth 1 V.structureMap
  have : IsLocallyNoetherian V.base := LocallyOfFiniteType.isLocallyNoetherian V.structureMap
  have : IsNormalScheme V.base := IsNormalScheme.of_smooth V.structureMap
  exact InvariantQuotient.isNormalScheme_quotient (gammaOneLevelThreeBaseAction B N)

end TauCeti.AlgebraicGeometry.ModuliProblem
