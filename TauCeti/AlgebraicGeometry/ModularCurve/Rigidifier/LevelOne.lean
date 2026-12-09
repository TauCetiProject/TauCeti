/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Gamma.Zero.One
public import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.AffineUniversal
public import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.LevelThree.Basic

/-!
# Affine targets for the level-one moduli problem

If three is invertible on the base, the relatively representable level-three rigidifier
constructs an affine scheme (`ModuliProblem.gammaZeroOneAffineQuotient`) that is universal among
natural maps from level-one cyclic structures to affine schemes
(`ModuliProblem.existsUnique_toGammaZeroOneAffineQuotient_desc`). This is the construction of
coarse moduli schemes as quotients of a rigidified moduli problem by its rigidifying group, due to
Katz and Mazur, in level one.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 8.1.1.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.ModuliProblem

variable (B : Scheme.{u})

/-- A basis of the three-torsion rigidifies a level-one cyclic structure. -/
noncomputable def gammaZeroOneLevelThreeRepresentableBy :
    (gammaZero B 1 ⊗ gammaNaive B 3).RepresentableBy (EllObj.universalLevelThree B) :=
  (gammaNaiveThreeRepresentableBy B).ofIso
    ((λ_ (gammaNaive B 3)).symm ≪≫ whiskerRightIso (gammaZeroOneIso B).symm _)

/-- The quotient of the level-three rigidification of the level-one cyclic moduli problem. -/
noncomputable abbrev gammaZeroOneAffineQuotient : Scheme.{u} :=
  (gammaNaiveRelRepData (B := B) (N := 3)).doubleQuotient
    (gammaZeroOneLevelThreeRepresentableBy B)

variable {B} (h₃ : ∀ b : B, (3 : B.residueField b) ≠ 0)

/-- The orbit of any local level-three rigidification defines the classifying map of a family. -/
noncomputable def toGammaZeroOneAffineQuotient {X : EllObj B} (a : (gammaZero B 1).obj (op X)) :
    X.base ⟶ gammaZeroOneAffineQuotient B :=
  (gammaNaiveRelRepData (B := B) (N := 3)).toDoubleQuotient
    (gammaZeroOneLevelThreeRepresentableBy B) hasProperty_flat_gammaNaiveRelRepData
    hasProperty_locallyOfFinitePresentation_gammaNaiveRelRepData
    (hasProperty_surjective_gammaNaiveRelRepData h₃) a

/-- The classifying map of a cyclic level-one structure commutes with base change. -/
@[simp] theorem toGammaZeroOneAffineQuotient_map {W X : EllObj B} (f : W ⟶ X)
    (a : (gammaZero B 1).obj (op X)) :
    toGammaZeroOneAffineQuotient h₃ ((gammaZero B 1).map f.op a) =
      f.base ≫ toGammaZeroOneAffineQuotient h₃ a :=
  RelRepData.toDoubleQuotient_map _ _ _ _ _ _ _

/-- For bases on which three is invertible, the level-one rigidifier quotient is universal for
natural invariants with values in any affine scheme. -/
theorem existsUnique_toGammaZeroOneAffineQuotient_desc {T : Scheme.{u}} [IsAffine T]
    (t : ∀ X : EllObj B, (gammaZero B 1).obj (op X) → (X.base ⟶ T))
    (ht : ∀ {W X : EllObj B} (f : W ⟶ X) (a : (gammaZero B 1).obj (op X)),
      f.base ≫ t X a = t W ((gammaZero B 1).map f.op a)) :
    ∃! k : gammaZeroOneAffineQuotient B ⟶ T, ∀ (X : EllObj B) (a : (gammaZero B 1).obj (op X)),
      toGammaZeroOneAffineQuotient h₃ a ≫ k = t X a :=
  RelRepData.existsUnique_toDoubleQuotient_desc _ (gammaZeroOneLevelThreeRepresentableBy B)
    hasProperty_flat_gammaNaiveRelRepData
    hasProperty_locallyOfFinitePresentation_gammaNaiveRelRepData
    (hasProperty_surjective_gammaNaiveRelRepData h₃) t ht

end TauCeti.AlgebraicGeometry.ModuliProblem
