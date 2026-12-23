/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Gamma.Zero.One
public import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.Quotient
public import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.LevelThree.Basic
import TauCeti.CategoryTheory.Yoneda

/-!
# Affine targets for the level-one cyclic moduli problem

A basis of the three-torsion rigidifies the level-one cyclic moduli problem `[Γ₀(1)]`: the universal
curve with a level-three basis represents the pairs of a level-one cyclic structure and a
level-three basis (`ModuliProblem.gammaZeroOneLevelThreeRepresentableBy`). The scheme
`ModuliProblem.gammaZeroOneAffineQuotient` is the affine coequalizer of the two projections from the
scheme of two level-three bases on that curve to its base. If three is invertible on the base, every
level-one cyclic structure has a classifying map to it
(`ModuliProblem.toGammaZeroOneAffineQuotient`), and it is universal among natural maps from
level-one cyclic structures to affine schemes
(`ModuliProblem.existsUnique_toGammaZeroOneAffineQuotient_desc`).

This is the universal property of the quotient of Katz and Mazur in level one, but only among affine
targets: neither universality for all target schemes nor a bijection on geometric points is shown.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 8.1.1 (coarse moduli schemes as quotients of rigidified
  moduli problems).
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

/-- The level-three basis classified by an arrow to the universal level-three curve, as part of a
level-one cyclic structure with a level-three basis, is the one classified by
`gammaNaiveThreeRepresentableBy`. -/
theorem gammaZeroOneLevelThreeRepresentableBy_homEquiv_snd {X : EllObj B}
    (f : X ⟶ EllObj.universalLevelThree B) :
    ((gammaZeroOneLevelThreeRepresentableBy B).homEquiv f).2 =
      (gammaNaiveThreeRepresentableBy B).homEquiv f := by
  rw [gammaZeroOneLevelThreeRepresentableBy, Functor.RepresentableBy.ofIso_homEquiv_apply]
  -- the inverse left unitor and the whiskering by a morphism of the first factor leave the second
  -- component of a pair unchanged, by definition of the cartesian structure on presheaves of types
  rfl

/-- The quotient of the level-three rigidification of the level-one cyclic moduli problem: the
affine coequalizer of the two projections from the scheme of two level-three bases on the universal
level-three curve to its base. -/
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

/-- The classifying map of the level-one cyclic structure on the universal level-three curve is the
projection to the quotient. -/
theorem toGammaZeroOneAffineQuotient_universalLevelThree
    (a : (gammaZero B 1).obj (op (EllObj.universalLevelThree B))) :
    toGammaZeroOneAffineQuotient h₃ a = (gammaNaiveRelRepData (B := B) (N := 3)).doubleQuotientπ
      (gammaZeroOneLevelThreeRepresentableBy B) := by
  -- `a` is the unique level-one cyclic structure, the one classified by the identity
  rw [Subsingleton.elim a ((gammaZeroOneLevelThreeRepresentableBy B).homEquiv (𝟙 _)).1,
    toGammaZeroOneAffineQuotient, RelRepData.toDoubleQuotient_fst_homEquiv, EllObj.id_base,
    Category.id_comp]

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
