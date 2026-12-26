/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.LevelThree.Cyclic.Action
import TauCeti.AlgebraicGeometry.ModularCurve.Gamma.Zero.Diamond
public import TauCeti.AlgebraicGeometry.ResidueField

/-!
# Geometric fibres of the forgetful map from simultaneous level structures

Generators of a fixed cyclic subgroup of invertible order over a field differ by a
unique diamond operator. At each geometric point the choices of a generator and
a level-three basis form one orbit under simultaneous change of markings.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  MonObj Matrix

namespace TauCeti.AlgebraicGeometry.ModuliProblem

variable {B : Scheme.{u}} {N : ℕ} {X : EllObj B}

/-- At a point where N is invertible, two markings of the same cyclic subgroup become
equal over the algebraic closure of the residue field after one change of markings. -/
theorem exists_comp_gammaOneLevelThreeAction_eq_of_geometricPoint
    (x : X.base) (hN : (N : X.base.residueField x) ≠ 0)
    (f g : X ⟶ gammaOneLevelThreeFamily B N)
    (h : (gammaZero B N).map f.op (gammaOneLevelThreeCyclic B N) =
      (gammaZero B N).map g.op (gammaOneLevelThreeCyclic B N)) :
    let t := X.baseChangeFunctorHom (Over.mk (X.base.fromSpecAlgebraicClosure x))
    ∃ k : CyclicLevelThreeGroup N, t ≫ f ≫ (gammaOneLevelThreeAction B N k).asIso.hom = t ≫ g := by
  let R := gammaOneLevelThreeRepresentableBy B N
  let K := AlgebraicClosure (X.base.residueField x)
  let v := X.base.fromSpecAlgebraicClosure x
  let b := v ≫ X.structureMap
  let E := X.curve.baseChange v
  let Y : EllObj B := ⟨_, b, E⟩
  let t := X.baseChangeFunctorHom (Over.mk v)
  have hn : (N : K) ≠ 0 := by
    rw [← map_natCast (algebraMap (X.base.residueField x) K)]
    exact (map_ne_zero _).mpr hN
  have hc : (gammaOneToGammaZero B N).app _ (R.homEquiv (t ≫ f)).1 =
      (gammaOneToGammaZero B N).app _ (R.homEquiv (t ≫ g)).1 := by
    rw [gammaOneToGammaZero_app_gammaOneLevelThreeRepresentableBy_homEquiv_fst,
      gammaOneToGammaZero_app_gammaOneLevelThreeRepresentableBy_homEquiv_fst]
    simp only [op_comp, Functor.map_comp_apply, h]
  -- Y is the base change along v. Use the explicit triple so the field-point action lemmas
  -- match the two markings without unfolding the base change functor.
  let a : (gammaOne B N ⊗ gammaNaive B 3).obj (op Y) := R.homEquiv (t ≫ f)
  let z : (gammaOne B N ⊗ gammaNaive B 3).obj (op Y) := R.homEquiv (t ≫ g)
  obtain ⟨u, hu, _⟩ := existsUnique_gammaOneDiamondHom_app_eq b E hn a.1 z.1 hc
  have h₃ : ((3 : ℕ) : K) ≠ 0 :=
    (Spec.natCast_residueField_ne_zero_iff default).mp
      ((naiveLevelEquiv Y a.2).property.natCast_residueField_ne_zero default)
  obtain ⟨m, hm, _⟩ := EllipticCurveGeom.IsFiberwiseInjective.existsUnique_eq_comp
    (E := E) h₃ (naiveLevelEquiv Y a.2).property (naiveLevelEquiv Y z.2).property
  let γ := MulOpposite.op (Matrix.GeneralLinearGroup.adjugateTranspose m)
  have hγ : (gammaNaiveAction B 3 γ).asIso.hom.app (op Y) a.2 = z.2 := by
    apply (naiveLevelEquiv Y).injective
    apply Subtype.ext
    unfold γ
    rw [naiveLevelEquiv_gammaNaiveAction_hom_app, MulOpposite.unop_op,
      Matrix.GeneralLinearGroup.adjugateTranspose_adjugateTranspose (Fintype.card_fin 2)]
    exact hm.symm
  refine ⟨⟨u, γ⟩, R.homEquiv.injective ?_⟩
  rw [← Category.assoc, homEquiv_comp_gammaOneLevelThreeAction]
  exact Prod.ext hu hγ

end TauCeti.AlgebraicGeometry.ModuliProblem
