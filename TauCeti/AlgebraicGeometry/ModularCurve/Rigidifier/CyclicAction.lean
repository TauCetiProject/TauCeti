/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Gamma.LevelGenerator
public import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.LevelThree.Geometry
public import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.FreeAction
public import TauCeti.Data.ZMod.Aut
import Mathlib.Data.ZMod.Units

/-!
# The change-of-level action over the cyclic moduli problem

The universal curve with a generator of order `N` and a full level-three basis carries
the simultaneous right action changing the generator and the basis. Its distinguished
cyclic subgroup is invariant under this action.
-/

public section

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry Matrix

universe u

namespace TauCeti.AlgebraicGeometry.ModuliProblem

/-- The group changing a generator of order `N` and a basis of the three-torsion.
The opposite groups act by precomposition on the level structures. -/
abbrev CyclicLevelThreeGroup (N : ℕ) := (ZMod N)ˣᵐᵒᵖ × (GL (Fin 2) (ZMod 3))ᵐᵒᵖ

instance (N : ℕ) : Finite (CyclicLevelThreeGroup N) :=
  Finite.of_equiv ((ZMod N)ˣ × GL (Fin 2) (ZMod 3))
    (Equiv.prodCongr MulOpposite.opEquiv MulOpposite.opEquiv)

variable (B : Scheme.{u}) (N : ℕ) [NeZero N]

/-- The indicated family represents the two simultaneous level structures. -/
noncomputable abbrev gammaOneLevelThreeRepresentableBy :
    (gammaOne B N ⊗ gammaNaive B 3).RepresentableBy (gammaOneLevelThreeFamily B N) :=
  (gammaOneRelRepData B N).tensorRepresentableBy (gammaNaiveThreeRepresentableBy B)

omit [NeZero N] in
/-- Forgetting both markings in a classifying map pulls back the universal cyclic subgroup. -/
theorem gammaOneLevelThreeRepresentableBy_forget {X : EllObj B}
    (f : X ⟶ gammaOneLevelThreeFamily B N) :
    (gammaOneToGammaZero B N).app _ ((gammaOneLevelThreeRepresentableBy B N).homEquiv f).1 =
      (gammaZero B N).map f.op (gammaOneLevelThreeCyclic B N) := by
  have hf := congrArg Prod.fst
    ((gammaOneRelRepData B N).tensorRepresentableBy_homEquiv (gammaNaiveThreeRepresentableBy B) f)
  rw [hf, gammaOneLevelThreeCyclic_eq, NatTrans.naturality_apply]

private noncomputable def generatorAction :
    (ZMod N)ˣᵐᵒᵖ →* Aut (gammaOne B N) :=
  (gammaOneIndexAction B N).comp (MonoidHom.op (zmodUnitsIndexAut N).toMonoidHom)

private theorem generatorAction_apply (u : (ZMod N)ˣᵐᵒᵖ) :
    generatorAction B N u = gammaOneIndexAction B N (.op (zmodUnitsIndexAut N u.unop)) :=
  (rfl)

private noncomputable def generatorBasisAction :
    CyclicLevelThreeGroup N →* Aut (gammaOne B N ⊗ gammaNaive B 3) where
  toFun g := Aut.of <| (generatorAction B N g.1).asIso ⊗ᵢ (gammaNaiveAction B 3 g.2).asIso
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
      (generatorAction B N g.1).asIso ⊗ᵢ (gammaNaiveAction B 3 g.2).asIso :=
  (rfl)

/-- The change-of-generator and change-of-basis action on the universal pointed family. -/
noncomputable def gammaOneLevelThreeAction :
    CyclicLevelThreeGroup N →* Aut (gammaOneLevelThreeFamily B N) :=
  (gammaOneLevelThreeRepresentableBy B N).autMulEquiv.toMonoidHom.comp (generatorBasisAction B N)

/-- Precomposing a classifying map with the action of `g` changes the generator of order `N` by
the unit `g.1` and the basis of the three-torsion by the matrix `g.2`. -/
theorem homEquiv_comp_gammaOneLevelThreeAction (g : CyclicLevelThreeGroup N)
    {X : EllObj B} (f : X ⟶ gammaOneLevelThreeFamily B N) :
    (gammaOneLevelThreeRepresentableBy B N).homEquiv
        (f ≫ (gammaOneLevelThreeAction B N g).asIso.hom) =
      ((gammaOneIndexAction B N (.op (zmodUnitsIndexAut N g.1.unop))).asIso.hom.app _
          ((gammaOneLevelThreeRepresentableBy B N).homEquiv f).1,
        (gammaNaiveAction B 3 g.2).asIso.hom.app _
          ((gammaOneLevelThreeRepresentableBy B N).homEquiv f).2) := by
  rw [gammaOneLevelThreeAction, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    Functor.RepresentableBy.homEquiv_comp_autMulEquiv_hom, generatorBasisAction_asIso,
    tensorIso_hom, Functor.Monoidal.tensorHom_app_apply, generatorAction_apply]

/-- The action fixes the universal cyclic subgroup scheme. -/
theorem gammaZero_map_gammaOneLevelThreeAction (g : CyclicLevelThreeGroup N) :
    (gammaZero B N).map (gammaOneLevelThreeAction B N g).asIso.hom.op
      (gammaOneLevelThreeCyclic B N) = gammaOneLevelThreeCyclic B N := by
  let V := gammaOneLevelThreeFamily B N
  let U := EllObj.universalLevelThree B
  let D := gammaOneRelRepData B N
  let R := gammaOneLevelThreeRepresentableBy B N
  let s := (gammaOneLevelThreeAction B N g).asIso.hom
  let σ := (generatorAction B N g.1).asIso.hom
  have hfst (f : V ⟶ V) : (R.homEquiv f).1 = (gammaOne B N).map f.op (D.universal U) :=
    congrArg Prod.fst (D.tensorRepresentableBy_homEquiv (gammaNaiveThreeRepresentableBy B) f)
  have hsid : (R.homEquiv (𝟙 V)).1 = D.universal U :=
    (hfst (𝟙 V)).trans (by simp)
  have hfst' : (gammaOne B N).map s.op (D.universal U) = σ.app _ (D.universal U) := by
    have e := (Prod.ext_iff.mp (homEquiv_comp_gammaOneLevelThreeAction B N g (𝟙 V))).1
    rw [Category.id_comp, Prod.fst, ← generatorAction_apply] at e
    exact (hfst s).symm.trans (e.trans (congrArg (σ.app (op V)) hsid))
  rw [gammaOneLevelThreeCyclic_eq, ← NatTrans.naturality_apply, hfst']
  exact congrArg (fun j : gammaOne B N ⟶ gammaZero B N ↦ j.app (op V) (D.universal U))
    (gammaOneIndexAction_hom_comp_gammaOneToGammaZero (.op (zmodUnitsIndexAut N g.1.unop)))

end TauCeti.AlgebraicGeometry.ModuliProblem
