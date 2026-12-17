/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.LevelThree.Geometry

/-!
# Forgetting the generator on the marked level-three family

The map from the universal curve with a point of exact order `N` and a level-three basis to the
universal level-three curve, which forgets the point (`ModuliProblem.forgetGammaOneLevelThree`), is
finite for every `N`, and étale where `N` is invertible. In level one the only point of exact order
one is the zero section, so forgetting it is an isomorphism, and its inverse composed with the map
at level `N` replaces the point by the zero section
(`ModuliProblem.gammaOneLevelThreeToLevelOne`). That map is finite, and étale where `N` is
invertible.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.ModuliProblem

variable (B : Scheme.{u})

/-- The map from the marked parameter to the universal curve with a level-three basis, which
forgets the point of exact order `N`. -/
noncomputable abbrev forgetGammaOneLevelThree (N : ℕ) :
    gammaOneLevelThreeFamily B N ⟶ EllObj.universalLevelThree B :=
  (EllObj.universalLevelThree B).baseChangeFunctorHom
    ((gammaOneRelRepData B N).rep (EllObj.universalLevelThree B))

/-- Forgetting the point is the projection from the scheme representing `[Γ₁(N)]`-structures on
base changes of the universal level-three curve to its base. -/
theorem forgetGammaOneLevelThree_base (N : ℕ) :
    (forgetGammaOneLevelThree B N).base =
      ((gammaOneRelRepData B N).rep (EllObj.universalLevelThree B)).hom :=
  EllObj.baseChangeFunctorHom_base _

instance (N : ℕ) : IsFinite (forgetGammaOneLevelThree B N).base := by
  rw [forgetGammaOneLevelThree_base]
  exact isFinite_gammaOneRelRepData_rep_hom _

instance : IsIso (forgetGammaOneLevelThree B 1) := by
  apply (EllObj.isIso_iff_isIso_base _ _).mpr
  rw [forgetGammaOneLevelThree_base]
  exact isIso_gammaOneRelRepData_one_rep_hom _

/-- The map of marked curves which replaces the point of exact order `N` by the zero section, the
unique point of exact order one. -/
noncomputable def gammaOneLevelThreeToLevelOne (N : ℕ) :
    gammaOneLevelThreeFamily B N ⟶ gammaOneLevelThreeFamily B 1 :=
  forgetGammaOneLevelThree B N ≫ inv (forgetGammaOneLevelThree B 1)

/-- Replacing the point by the zero section and then forgetting it is forgetting the point. -/
@[reassoc (attr := simp)]
theorem gammaOneLevelThreeToLevelOne_comp_forgetGammaOneLevelThree (N : ℕ) :
    gammaOneLevelThreeToLevelOne B N ≫ forgetGammaOneLevelThree B 1 =
      forgetGammaOneLevelThree B N := by
  rw [gammaOneLevelThreeToLevelOne, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

instance (N : ℕ) : IsFinite (gammaOneLevelThreeToLevelOne B N).base := by
  rw [gammaOneLevelThreeToLevelOne, EllObj.comp_base]
  infer_instance

/-- Forgetting the generator between marked parameter schemes is étale at invertible level. -/
theorem etale_gammaOneLevelThreeToLevelOne_base (N : ℕ)
    (hN : ∀ b : B, (N : B.residueField b) ≠ 0) : Etale (gammaOneLevelThreeToLevelOne B N).base := by
  have : Etale (forgetGammaOneLevelThree B N).base := by
    rw [forgetGammaOneLevelThree_base]
    exact etale_gammaOneRelRepData_rep_hom hN _
  rw [gammaOneLevelThreeToLevelOne, EllObj.comp_base]
  infer_instance

end TauCeti.AlgebraicGeometry.ModuliProblem
