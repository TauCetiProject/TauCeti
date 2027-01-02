/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.LevelThree.Cover
public import TauCeti.AlgebraicGeometry.ModularCurve.Comparison
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
public import TauCeti.AlgebraicGeometry.Noetherian

/-!
# The base of the pointed full level-three family

The base of the universal level-three curve is smooth of relative dimension one over the base
scheme (`EllObj.smoothOfRelativeDimension_universalLevelThree_structureMap`). Adding a point of
exact order `N` gives a finite morphism to it, for every `N`
(`ModuliProblem.isFinite_gammaOneRelRepData_rep_hom`; for `N = 0` its source is empty), which is
étale if `N` is invertible on the base of the universal level-three curve
(`ModuliProblem.etale_gammaOneRelRepData_rep_hom`). So for every `N` the base of the universal curve
with a point of exact order `N` and a level-three basis is affine over the base scheme and
Noetherian over a Noetherian base, and it is smooth of relative dimension one if `N` is invertible
on the base of the universal level-three curve. As three is invertible there, this last hypothesis
holds for `N = 3` over every base scheme.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry.ModuliProblem

variable (B : Scheme.{u}) (N : ℕ)

/-- The base of the universal curve carrying a point of exact order `N` and a level-three basis
is affine over the base scheme. -/
instance isAffineHom_gammaOneLevelThreeFamily_structureMap :
    IsAffineHom (gammaOneLevelThreeFamily B N).structureMap := by
  have : MorphismProperty.IsStableUnderComposition @IsAffineHom.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have hD : (gammaOneRelRepData B N).HasProperty @IsAffineHom :=
    (hasProperty_isFinite_gammaOneRelRepData B N).mono fun _ _ _ (_ : IsFinite _) ↦ inferInstance
  exact hD.baseChangeFunctor_obj_rep_structureMap _ inferInstance

/-- If `N` is invertible on the base of the universal level-three curve, the base of the universal
pointed full level-three curve is smooth of relative dimension one over the base scheme. The level
need not be invertible on `B`. -/
theorem smoothOfRelativeDimension_gammaOneLevelThreeFamily_structureMap
    (hN : ∀ x : (EllObj.universalLevelThree B).base,
      (N : (EllObj.universalLevelThree B).base.residueField x) ≠ 0) :
    SmoothOfRelativeDimension 1 (gammaOneLevelThreeFamily B N).structureMap := by
  let U := EllObj.universalLevelThree B
  have := etale_gammaOneRelRepData_rep_hom U hN
  rw [gammaOneLevelThreeFamily_structureMap]
  -- An étale morphism is smooth of relative dimension `0`, and relative dimensions add up. The
  -- rewrite leaves the source of the composite written as the base of the family. Restate it as
  -- the representing scheme, where the instances for the two factors live; the two agree by
  -- `gammaOneLevelThreeFamily_base`, which holds by unfolding.
  exact inferInstanceAs
    (SmoothOfRelativeDimension (0 + 1) (((gammaOneRelRepData B N).rep U).hom ≫ U.structureMap))

/-- Over a Noetherian base the parameter scheme of the pointed full level-three family
is Noetherian. -/
instance isNoetherian_gammaOneLevelThreeFamily_base [IsNoetherian B] :
    IsNoetherian (gammaOneLevelThreeFamily B N).base := by
  let U := EllObj.universalLevelThree B
  have : Smooth U.structureMap := SmoothOfRelativeDimension.smooth 1 _
  have : IsNoetherian U.base := isNoetherian_of_finiteType U.structureMap
  rw [gammaOneLevelThreeFamily_base]
  exact isNoetherian_of_finiteType ((gammaOneRelRepData B N).rep U).hom

end TauCeti.AlgebraicGeometry.ModuliProblem
