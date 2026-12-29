/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.LevelThree.Cyclic.Action
public import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Glued.Basic
public import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.LevelThree.Geometry

/-!
# The quotient of the marked level-three parameter scheme

The structure morphism is affine over any base. The preimages of affine opens of the base
give invariant affine charts, so the finite group quotient exists over the whole base.
On each chart the quotient is the spectrum of the invariant ring.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics
  Studies 108, Princeton University Press, 1985, §8.1.1.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.InvariantQuotient

universe u

namespace TauCeti.AlgebraicGeometry.ModuliProblem

variable (B : Scheme.{u}) (N : ℕ)

/-- The preimages of affine opens in the base form an invariant affine cover. -/
theorem hasInvariantAffineCover_gammaOneLevelThreeBaseAction :
    HasInvariantAffineCover (gammaOneLevelThreeBaseAction B N) :=
  hasInvariantAffineCover_of_isAffineHom (gammaOneLevelThreeFamily B N).structureMap
    (gammaOneLevelThreeBaseAction_structureMap B N)

/-- The quotient by changes of generator and level-three basis. -/
noncomputable abbrev cyclicInvariantQuotient : Scheme.{u} :=
  quotient (gammaOneLevelThreeBaseAction B N)

/-- The projection forgetting the markings. -/
noncomputable abbrev cyclicInvariantProjection :
    (gammaOneLevelThreeFamily B N).base ⟶ cyclicInvariantQuotient B N :=
  projection _ (hasInvariantAffineCover_gammaOneLevelThreeBaseAction B N)

/-- The structure morphism to B induced by the structure morphism of the marked family. -/
noncomputable abbrev cyclicInvariantStructureMap : cyclicInvariantQuotient B N ⟶ B :=
  desc _ _ (gammaOneLevelThreeBaseAction_structureMap B N)

/-- The invariant quotient is a scheme over the base of the marked family. -/
noncomputable instance cyclicInvariantQuotientOver : (cyclicInvariantQuotient B N).Over B :=
  ⟨cyclicInvariantStructureMap B N⟩

/-- The structure morphism over the base is the one descended from the marked family. -/
@[simp]
theorem cyclicInvariantQuotient_over :
    cyclicInvariantQuotient B N ↘ B = cyclicInvariantStructureMap B N :=
  (rfl)

/-- Changing the generator and the level-three basis leaves the projection unchanged. -/
@[reassoc (attr := simp)]
lemma gammaOneLevelThreeAction_cyclicInvariantProjection (g : CyclicLevelThreeGroup N) :
    (gammaOneLevelThreeAction B N g).asIso.hom.base ≫ cyclicInvariantProjection B N =
      cyclicInvariantProjection B N := by
  rw [← gammaOneLevelThreeBaseAction_asIso_hom]
  exact asIso_hom_projection (hasInvariantAffineCover_gammaOneLevelThreeBaseAction B N) g

/-- The projection to the quotient is a morphism over B. -/
@[reassoc]
lemma cyclicInvariantProjection_cyclicInvariantStructureMap :
    cyclicInvariantProjection B N ≫ cyclicInvariantStructureMap B N =
      (gammaOneLevelThreeFamily B N).structureMap :=
  projection_desc (hasInvariantAffineCover_gammaOneLevelThreeBaseAction B N) _
    (gammaOneLevelThreeBaseAction_structureMap B N)

instance : IsAffineHom (cyclicInvariantStructureMap B N) :=
  isAffineHom_desc _ (gammaOneLevelThreeBaseAction_structureMap B N)

instance [IsAffine B] : IsAffine (cyclicInvariantQuotient B N) :=
  isAffine_of_isAffineHom (cyclicInvariantStructureMap B N)

/-- The marked family has finite projection even at primes dividing N. -/
instance isFinite_cyclicInvariantProjection : IsFinite (cyclicInvariantProjection B N) := by
  have : LocallyOfFiniteType (gammaOneLevelThreeFamily B N).structureMap := by
    let U := EllObj.universalLevelThree B
    have : Smooth U.structureMap := SmoothOfRelativeDimension.smooth 1 _
    rw [gammaOneLevelThreeFamily_structureMap]
    -- As in isAffineHom_gammaOneLevelThreeFamily_structureMap, the source is the representing
    -- scheme by gammaOneLevelThreeFamily_base, so the instances for the two factors apply.
    exact inferInstanceAs
      (LocallyOfFiniteType (((gammaOneRelRepData B N).rep U).hom ≫ U.structureMap))
  exact isFinite_projection_of_locallyOfFiniteType
    (hasInvariantAffineCover_gammaOneLevelThreeBaseAction B N) _
    (gammaOneLevelThreeBaseAction_structureMap B N)

end TauCeti.AlgebraicGeometry.ModuliProblem
