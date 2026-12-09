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
scheme, since the ring of the level-three normal form is standard smooth of relative dimension one
over the integers (`WeierstrassCurve.UniversalLevelThree.smoothOfRelativeDimension_terminal_from`).
Adding a point of exact order `N` gives a finite morphism to it, for every `N`
(`ModuliProblem.isFinite_gammaOneRelRepData_rep_hom`; for `N = 0` its source is empty), which is
étale where `N` is invertible. So for every `N` the base of the universal curve with a point of
exact order `N` and a level-three basis is affine over the base scheme and Noetherian over a
Noetherian base, and it is smooth of relative dimension one where `N` is invertible.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry.ModuliProblem

variable (B : Scheme.{u}) (N : ℕ)

/-- The universal full level-three parameter is smooth of relative dimension one over the
base. -/
instance smoothOfRelativeDimension_universalLevelThree_structureMap :
    SmoothOfRelativeDimension 1 (EllObj.universalLevelThree B).structureMap :=
  MorphismProperty.of_isPullback (IsPullback.of_hasBinaryProduct' _ _).flip inferInstance

/-- The base of the universal curve carrying a point of exact order `N` and a level-three basis
is affine over the base scheme. -/
instance isAffineHom_gammaOneLevelThreeFamily_structureMap :
    IsAffineHom (gammaOneLevelThreeFamily B N).structureMap := by
  let U := EllObj.universalLevelThree B
  rw [gammaOneLevelThreeFamily_structureMap]
  -- The rewrite leaves the source of the composite written as the base of the family. Restate it
  -- as the representing scheme, where the instances for the two factors live; the two agree by
  -- `gammaOneLevelThreeFamily_base`, which holds by unfolding.
  exact inferInstanceAs (IsAffineHom (((gammaOneRelRepData B N).rep U).hom ≫ U.structureMap))

/-- With `N` invertible, the base of the universal pointed full level-three curve is
smooth of relative dimension one. -/
theorem smoothOfRelativeDimension_gammaOneLevelThreeFamily_structureMap
    (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    SmoothOfRelativeDimension 1 (gammaOneLevelThreeFamily B N).structureMap := by
  let U := EllObj.universalLevelThree B
  have := etale_gammaOneRelRepData_rep_hom hN U
  rw [gammaOneLevelThreeFamily_structureMap]
  -- An étale morphism is smooth of relative dimension `0`, and relative dimensions add up. As in
  -- `isAffineHom_gammaOneLevelThreeFamily_structureMap`, the source is restated as the
  -- representing scheme.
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
