/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.CyclicAction

/-!
# Forgetting the generator on the marked level-three family

The map to the universal level-three family obtained by forgetting the order-N generator is
finite. In level one the unique generator gives an inverse, so comparison with the marked
level-one family is finite at every positive level.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.ModuliProblem

variable (B : Scheme.{u})

/-- The universal level-one generator adds no parameter to any elliptic curve. -/
instance isIso_gammaOneOneRep (X : EllObj B) : IsIso ((gammaOneRelRepData B 1).rep X).hom := by
  let D := gammaOneRelRepData B 1
  let A := D.rep X
  let S := Over.mk (𝟙 X.base)
  let R := D.representableBy X
  let s : S ⟶ A := R.homEquiv.symm (default : (gammaOne B 1).obj (op (X.baseChangeFunctor.obj S)))
  let p : A ⟶ S := Over.homMk A.hom (Category.comp_id _)
  have h : p ≫ s = 𝟙 A := by
    apply R.homEquiv.injective
    exact @Subsingleton.elim ((gammaOne B 1).obj (op (X.baseChangeFunctor.obj A))) _ _ _
  exact ⟨⟨s.left, congrArg Over.Hom.left h, Over.w s⟩⟩

/-- The map from the marked parameter to the universal curve with a level-three basis. -/
noncomputable abbrev forgetGammaOneLevelThree (N : ℕ) :
    gammaOneLevelThreeFamily B N ⟶ EllObj.universalLevelThree B :=
  (EllObj.universalLevelThree B).baseChangeFunctorHom
    ((gammaOneRelRepData B N).rep (EllObj.universalLevelThree B))

instance (N : ℕ) [NeZero N] : IsFinite (forgetGammaOneLevelThree B N).base := by
  rw [forgetGammaOneLevelThree, EllObj.baseChangeFunctorHom_base]
  exact (gammaOneRelRepData B N).hasProperty_iff.mp (hasProperty_isFinite_gammaOneRelRepData B N) _

instance : IsIso (forgetGammaOneLevelThree B 1) := by
  apply (EllObj.isIso_iff_isIso_base _ _).mpr
  rw [forgetGammaOneLevelThree, EllObj.baseChangeFunctorHom_base]
  exact isIso_gammaOneOneRep B (EllObj.universalLevelThree B)

/-- The map of marked curves which replaces the generator by the unique level-one generator. -/
noncomputable def gammaOneLevelThreeToLevelOne (N : ℕ) :
    gammaOneLevelThreeFamily B N ⟶ gammaOneLevelThreeFamily B 1 :=
  forgetGammaOneLevelThree B N ≫ inv (forgetGammaOneLevelThree B 1)

instance (N : ℕ) [NeZero N] : IsFinite (gammaOneLevelThreeToLevelOne B N).base := by
  rw [gammaOneLevelThreeToLevelOne, EllObj.comp_base]
  infer_instance

/-- Forgetting the generator between marked parameter schemes is étale at invertible level. -/
theorem etale_gammaOneLevelThreeToLevelOne (N : ℕ)
    (hN : ∀ b : B, (N : B.residueField b) ≠ 0) : Etale (gammaOneLevelThreeToLevelOne B N).base := by
  have : Etale (forgetGammaOneLevelThree B N).base := by
    rw [forgetGammaOneLevelThree, EllObj.baseChangeFunctorHom_base]
    exact (gammaOneRelRepData B N).hasProperty_iff.mp
      (hasProperty_etale_gammaOneRelRepData B N hN) _
  rw [gammaOneLevelThreeToLevelOne, EllObj.comp_base]
  infer_instance

end TauCeti.AlgebraicGeometry.ModuliProblem
