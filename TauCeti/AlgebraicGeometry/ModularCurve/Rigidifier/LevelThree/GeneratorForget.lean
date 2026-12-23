/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Comparison
public import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.LevelThree.CyclicAction

/-!
# Forgetting the generator on the marked level-three family

Forgetting the point is an arrow from the universal curve with a point of exact order `N` and a
level-three basis to the universal level-three curve (`ModuliProblem.forgetGammaOneLevelThree`).
In level one the only point of exact order one is the zero section, so this arrow of families is an
isomorphism. Its inverse composed with the arrow at level `N` replaces the point by the zero
section (`ModuliProblem.gammaOneLevelThreeToLevelOne`).

Both arrows induce morphisms between the bases of the families, the parameter schemes. These base
morphisms are finite for every `N`. They are étale if `N` is invertible on the base of the universal
level-three curve (`ModuliProblem.etale_forgetGammaOneLevelThree_base`,
`ModuliProblem.etale_gammaOneLevelThreeToLevelOne_base`).

Both arrows discard the unit in the action of `(ℤ/Nℤ)ˣ × GL₂(ℤ/3ℤ)` on the marked family and keep
the change of basis (`ModuliProblem.gammaOneLevelThreeAction_hom_comp_forgetGammaOneLevelThree`,
`ModuliProblem.gammaOneLevelThreeAction_hom_comp_gammaOneLevelThreeToLevelOne`), so they descend to
quotients by these actions.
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

/-- Forgetting the point of the pair classified by `f` leaves its level-three basis. -/
theorem gammaNaiveThreeRepresentableBy_homEquiv_comp_forgetGammaOneLevelThree {N : ℕ}
    {X : EllObj B} (f : X ⟶ gammaOneLevelThreeFamily B N) :
    (gammaNaiveThreeRepresentableBy B).homEquiv (f ≫ forgetGammaOneLevelThree B N) =
      ((gammaOneLevelThreeRepresentableBy B N).homEquiv f).2 :=
  (congrArg Prod.snd ((gammaOneRelRepData B N).tensorRepresentableBy_homEquiv
    (gammaNaiveThreeRepresentableBy B) f)).symm

/-- **Forgetting the point is equivariant**: it intertwines the action of a unit and a matrix on
the marked family with the action of the matrix on the universal level-three curve. -/
@[reassoc]
theorem gammaOneLevelThreeAction_hom_comp_forgetGammaOneLevelThree {N : ℕ}
    (g : CyclicLevelThreeGroup N) :
    (gammaOneLevelThreeAction B N g).asIso.hom ≫ forgetGammaOneLevelThree B N =
      forgetGammaOneLevelThree B N ≫
        ((gammaNaiveThreeRepresentableBy B).autMulEquiv (gammaNaiveAction B 3 g.2)).asIso.hom := by
  apply (gammaNaiveThreeRepresentableBy B).homEquiv.injective
  have h := congrArg Prod.snd (homEquiv_comp_gammaOneLevelThreeAction B N g (𝟙 _))
  simp only [Category.id_comp] at h
  rw [gammaNaiveThreeRepresentableBy_homEquiv_comp_forgetGammaOneLevelThree, h,
    Functor.RepresentableBy.homEquiv_comp_autMulEquiv_hom,
    ← gammaNaiveThreeRepresentableBy_homEquiv_comp_forgetGammaOneLevelThree, Category.id_comp]

instance (N : ℕ) : IsFinite (forgetGammaOneLevelThree B N).base := by
  rw [forgetGammaOneLevelThree_base]
  exact isFinite_gammaOneRelRepData_rep_hom _

/-- The morphism of parameter schemes which forgets the point is étale if the level is invertible
on the base of the universal level-three curve. -/
theorem etale_forgetGammaOneLevelThree_base (N : ℕ)
    (hN : ∀ x : (EllObj.universalLevelThree B).base,
      (N : (EllObj.universalLevelThree B).base.residueField x) ≠ 0) :
    Etale (forgetGammaOneLevelThree B N).base := by
  rw [forgetGammaOneLevelThree_base]
  exact etale_gammaOneRelRepData_rep_hom _ hN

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

/-- **Replacing the point by the zero section is equivariant**: it intertwines the action of a unit
and a matrix at level `N` with the action of the same matrix, and any unit, at level one. -/
@[reassoc]
theorem gammaOneLevelThreeAction_hom_comp_gammaOneLevelThreeToLevelOne {N : ℕ}
    (g : CyclicLevelThreeGroup N) (a : (ZMod 1)ˣ) :
    (gammaOneLevelThreeAction B N g).asIso.hom ≫ gammaOneLevelThreeToLevelOne B N =
      gammaOneLevelThreeToLevelOne B N ≫ (gammaOneLevelThreeAction B 1 (a, g.2)).asIso.hom := by
  rw [← cancel_mono (forgetGammaOneLevelThree B 1), Category.assoc, Category.assoc,
    gammaOneLevelThreeToLevelOne_comp_forgetGammaOneLevelThree,
    gammaOneLevelThreeAction_hom_comp_forgetGammaOneLevelThree,
    gammaOneLevelThreeAction_hom_comp_forgetGammaOneLevelThree,
    gammaOneLevelThreeToLevelOne_comp_forgetGammaOneLevelThree_assoc]

instance (N : ℕ) : IsFinite (gammaOneLevelThreeToLevelOne B N).base := by
  rw [gammaOneLevelThreeToLevelOne, EllObj.comp_base]
  infer_instance

/-- The morphism of parameter schemes which replaces the point by the zero section is étale if the
level is invertible on the base of the universal level-three curve. -/
theorem etale_gammaOneLevelThreeToLevelOne_base (N : ℕ)
    (hN : ∀ x : (EllObj.universalLevelThree B).base,
      (N : (EllObj.universalLevelThree B).base.residueField x) ≠ 0) :
    Etale (gammaOneLevelThreeToLevelOne B N).base := by
  have := etale_forgetGammaOneLevelThree_base B N hN
  rw [gammaOneLevelThreeToLevelOne, EllObj.comp_base]
  infer_instance

end TauCeti.AlgebraicGeometry.ModuliProblem
