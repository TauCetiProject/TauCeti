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

variable {B : Scheme.{u}} {N : ℕ} {K : Type u} [Field K] [IsSepClosed K]

/-- Over a separably closed field where N is invertible, two markings of the same cyclic
subgroup differ by a simultaneous change of generator and level-three basis. -/
theorem exists_comp_gammaOneLevelThreeAction_eq_of_isSepClosed
    {b : Spec (.of K) ⟶ B} {E : EllipticCurveGeom (Spec (.of K))} (hN : (N : K) ≠ 0)
    (f g : (⟨_, b, E⟩ : EllObj B) ⟶ gammaOneLevelThreeFamily B N)
    (h : (gammaZero B N).map f.op (gammaOneLevelThreeCyclic B N) =
      (gammaZero B N).map g.op (gammaOneLevelThreeCyclic B N)) :
    ∃ k : CyclicLevelThreeGroup N, f ≫ (gammaOneLevelThreeAction B N k).asIso.hom = g := by
  let R := gammaOneLevelThreeRepresentableBy B N
  let Y : EllObj B := ⟨_, b, E⟩
  have hc : (gammaOneToGammaZero B N).app _ (R.homEquiv f).1 =
      (gammaOneToGammaZero B N).app _ (R.homEquiv g).1 := by
    rw [gammaOneToGammaZero_app_gammaOneLevelThreeRepresentableBy_homEquiv_fst,
      gammaOneToGammaZero_app_gammaOneLevelThreeRepresentableBy_homEquiv_fst]
    exact h
  let a : (gammaOne B N ⊗ gammaNaive B 3).obj (op Y) := R.homEquiv f
  let z : (gammaOne B N ⊗ gammaNaive B 3).obj (op Y) := R.homEquiv g
  obtain ⟨u, hu, _⟩ := existsUnique_gammaOneDiamondHom_app_eq b E hN a.1 z.1 hc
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
  rw [homEquiv_comp_gammaOneLevelThreeAction]
  exact Prod.ext hu hγ

end TauCeti.AlgebraicGeometry.ModuliProblem
