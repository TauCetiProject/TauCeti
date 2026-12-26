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

/-- The simultaneous action on the base of the universal family. -/
noncomputable def gammaOneLevelThreeBaseAction :
    CyclicLevelThreeGroup N →* Aut (gammaOneLevelThreeFamily B N).base :=
  ((EllObj.forget B ⋙ Over.forget B).mapAut _).comp (gammaOneLevelThreeAction B N)

/-- Forgetting the curve takes the simultaneous change of markings to its base map. -/
@[simp]
theorem gammaOneLevelThreeBaseAction_asIso_hom (g : CyclicLevelThreeGroup N) :
    (gammaOneLevelThreeBaseAction B N g).asIso.hom =
      (gammaOneLevelThreeAction B N g).asIso.hom.base :=
  (rfl)

/-- Changes of markings act over the base. -/
theorem gammaOneLevelThreeBaseAction_structureMap (g : CyclicLevelThreeGroup N) :
    (gammaOneLevelThreeBaseAction B N g).asIso.hom ≫ (gammaOneLevelThreeFamily B N).structureMap =
      (gammaOneLevelThreeFamily B N).structureMap := by
  rw [gammaOneLevelThreeBaseAction_asIso_hom, EllObj.Hom.base_structureMap]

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

instance : IsAffineHom (cyclicInvariantStructureMap B N) :=
  isAffineHom_desc _ (gammaOneLevelThreeBaseAction_structureMap B N)

/-- The marked family has finite projection even at primes dividing N. -/
instance isFinite_cyclicInvariantProjection : IsFinite (cyclicInvariantProjection B N) := by
  have : LocallyOfFiniteType (cyclicInvariantProjection B N ≫ cyclicInvariantStructureMap B N) := by
    rw [cyclicInvariantProjection, cyclicInvariantStructureMap, projection_desc]
    let U := EllObj.universalLevelThree B
    have : Smooth U.structureMap := SmoothOfRelativeDimension.smooth 1 _
    rw [gammaOneLevelThreeFamily_structureMap]
    -- As in isAffineHom_gammaOneLevelThreeFamily_structureMap, the source is the representing
    -- scheme by gammaOneLevelThreeFamily_base, so the instances for the two factors apply.
    exact inferInstanceAs
      (LocallyOfFiniteType (((gammaOneRelRepData B N).rep U).hom ≫ U.structureMap))
  exact (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).mpr
    ⟨inferInstance, locallyOfFiniteType_of_comp _ (cyclicInvariantStructureMap B N)⟩

end TauCeti.AlgebraicGeometry.ModuliProblem
