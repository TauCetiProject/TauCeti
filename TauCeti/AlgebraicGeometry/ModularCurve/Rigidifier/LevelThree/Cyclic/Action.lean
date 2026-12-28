/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.LevelThree.Cover
public import TauCeti.CategoryTheory.Aut.Representable
import Mathlib.Data.ZMod.Units
import TauCeti.CategoryTheory.Monoidal.Cartesian.FunctorCategory

/-!
# The change-of-level action over the cyclic moduli problem

The universal curve with a point of exact order `N` and a basis of its three-torsion carries the
right action of `(ℤ/Nℤ)ˣ × GL₂(ℤ/3ℤ)` changing the point by a unit, through the diamond operators
`ModuliProblem.gammaOneDiamond`, and the basis by a matrix, through `ModuliProblem.gammaNaiveAction`
(`ModuliProblem.gammaOneLevelThreeAction`). It is defined for every level `N`, including zero. Its
distinguished cyclic subgroup is invariant under this action
(`ModuliProblem.gammaZero_map_gammaOneLevelThreeAction`), since a unit multiple of the point
generates the same subgroup.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 7.4.2 (the action `P ↦ uP` of `(ℤ/Nℤ)ˣ` on `[Γ₁(N)]`).
-/

public section

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry Matrix MonObj

universe u

namespace TauCeti.AlgebraicGeometry.ModuliProblem

/-- The group changing a generator of order `N` and a basis of the three-torsion.
Units act by the diamond operators `gammaOneDiamond`, and matrices act on the right by
`gammaNaiveAction`, that is, through the opposite group. -/
abbrev CyclicLevelThreeGroup (N : ℕ) := (ZMod N)ˣ × (GL (Fin 2) (ZMod 3))ᵐᵒᵖ

instance (N : ℕ) : Finite (CyclicLevelThreeGroup N) :=
  Finite.of_equiv ((ZMod N)ˣ × GL (Fin 2) (ZMod 3))
    (Equiv.prodCongr (Equiv.refl _) MulOpposite.opEquiv)

variable (B : Scheme.{u}) (N : ℕ)

private noncomputable def generatorBasisAction :
    CyclicLevelThreeGroup N →* Aut (gammaOne B N ⊗ gammaNaive B 3) where
  toFun g := Aut.of <| (gammaOneDiamond B N g.1).asIso ⊗ᵢ (gammaNaiveAction B 3 g.2).asIso
  map_one' := by
    apply Aut.ext
    apply Iso.ext
    simp
  map_mul' g h := by
    apply Aut.ext
    apply Iso.ext
    simp [Aut.mul_asIso]

private theorem generatorBasisAction_asIso (g : CyclicLevelThreeGroup N) :
    (generatorBasisAction B N g).asIso =
      (gammaOneDiamond B N g.1).asIso ⊗ᵢ (gammaNaiveAction B 3 g.2).asIso :=
  (rfl)

/-- The change-of-generator and change-of-basis action on the universal pointed family: the
automorphism of the representing object along which the universal pair of a point of exact order
`N` and a level-three basis pulls back to the pair changed by `g`
(`homEquiv_comp_gammaOneLevelThreeAction`). It follows `ModuliProblem.simultaneousAction`, which
acts through the second factor of a simultaneous problem alone; here both factors carry actions,
the diamond operators `gammaOneDiamond` on the point and `gammaNaiveAction` on the basis. -/
noncomputable def gammaOneLevelThreeAction :
    CyclicLevelThreeGroup N →* Aut (gammaOneLevelThreeFamily B N) :=
  (gammaOneLevelThreeRepresentableBy B N).autMulEquiv.toMonoidHom.comp (generatorBasisAction B N)

/-- Postcomposing a classifying map with the action of `g` changes the point of exact order `N` by
the unit `g.1` and the basis of the three-torsion by the matrix `g.2`. -/
theorem homEquiv_comp_gammaOneLevelThreeAction (g : CyclicLevelThreeGroup N)
    {X : EllObj B} (f : X ⟶ gammaOneLevelThreeFamily B N) :
    (gammaOneLevelThreeRepresentableBy B N).homEquiv
        (f ≫ (gammaOneLevelThreeAction B N g).asIso.hom) =
      ((gammaOneDiamondHom g.1).app _
          ((gammaOneLevelThreeRepresentableBy B N).homEquiv f).1,
        (gammaNaiveAction B 3 g.2).asIso.hom.app _
          ((gammaOneLevelThreeRepresentableBy B N).homEquiv f).2) := by
  simp only [gammaOneLevelThreeAction, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    Functor.RepresentableBy.homEquiv_comp_autMulEquiv_hom, generatorBasisAction_asIso,
    tensorIso_hom, Functor.Monoidal.tensorHom_app_apply, gammaOneDiamond_asIso_hom]

/-- The action fixes the universal cyclic subgroup scheme: changing the point by a unit does not
change the subgroup it generates (`gammaOneDiamondHom_gammaOneToGammaZero`). -/
@[simp]
theorem gammaZero_map_gammaOneLevelThreeAction (g : CyclicLevelThreeGroup N) :
    (gammaZero B N).map (gammaOneLevelThreeAction B N g).asIso.hom.op
      (gammaOneLevelThreeCyclic B N) = gammaOneLevelThreeCyclic B N := by
  -- the action moves the universal point by the unit `g.1`
  have h := congrArg Prod.fst (homEquiv_comp_gammaOneLevelThreeAction B N g (𝟙 _))
  simp only [Category.id_comp] at h
  rw [← gammaOneToGammaZero_app_gammaOneLevelThreeRepresentableBy_homEquiv_fst, h,
    gammaOneDiamondHom_app_gammaOneToGammaZero_app_apply,
    gammaOneToGammaZero_app_gammaOneLevelThreeRepresentableBy_homEquiv_fst, op_id,
    Functor.map_id_apply]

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

end TauCeti.AlgebraicGeometry.ModuliProblem
