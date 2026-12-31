/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.RightDerived
public import TauCeti.CategoryTheory.Monoidal.Rigid.ProjectionFormula

import TauCeti.CategoryTheory.Monoidal.Rigid.Exact

/-!
# The tensor identity for the right derived functors of a right adjoint

Let `L : D ⥤ C` be a monoidal functor between abelian categories with right adjoint `R`, and let `Y`
be an object of `D` with right dual `Y'`. Suppose that the tensor products with `Y` and `L Y`
preserve epimorphisms, and that the one with `L Y'` preserves monomorphisms. Then the tensor
identity `Y ⊗ R N ≅ R (L Y ⊗ N)` (`CategoryTheory.Adjunction.tensorIdentityIso`) holds for every
right derived functor of `R`:

`Y ⊗ Rⁿ N ≅ Rⁿ (L Y ⊗ N)`.

For example, `L` can be the restriction from rational representations of an algebraic group to
those of a closed subgroup, or from type-1 (integrable) modules over a quantum group to those over
a subalgebra such as the Borel subalgebra. Then `R` is induction in the sense of Jantzen, that is,
the right adjoint of restriction. For abstract groups this functor is called coinduction
(`Rep.coind`).

## Main definitions

* `CategoryTheory.Adjunction.rightDerivedTensorIdentityIso`: the tensor identity for the right
  derived functors.

## Main results

* `whiskerLeft_toRightDerivedZero_app_comp_rightDerivedTensorIdentityIso_hom_app`, in the namespace
  `CategoryTheory.Adjunction`: in degree zero it is the tensor identity for `R`.
* `CategoryTheory.Adjunction.rightDerivedTensorIdentityIso_app_injectiveResolution`: its value on
  any injective resolution.
* `CategoryTheory.Adjunction.whiskerRight_comp_rightDerivedTensorIdentityIso_hom_app`:
  naturality in a map between two objects satisfying the same duality and exactness hypotheses.

The proof applies `CategoryTheory.Functor.app_rightDerived_obj_comp_rightDerivedCompIso_hom_app`
to `CategoryTheory.Adjunction.tensorIdentityIso_naturality_left`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.4.8.
* The construction generalizes
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.higherDirectImageTensorLeftIso` in
  `TauCeti/AlgebraicGeometry/Cohomology/HigherDirectImage/ProjectionFormula.lean`.
-/

public section

noncomputable section

open CategoryTheory.MonoidalCategory

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {L : D ⥤ C} [L.Monoidal] {R : C ⥤ D} (adj : L ⊣ R) (Y Y' : D) [ExactPairing Y Y']
  [Abelian C] [Abelian D] [HasInjectiveResolutions C] [R.Additive]
  [(tensorLeft Y).PreservesEpimorphisms] [(tensorLeft (L.obj Y)).PreservesEpimorphisms]
  [(tensorLeft (L.obj Y')).PreservesMonomorphisms]

/-- **The tensor identity for right derived functors.** For a monoidal functor `L` with right
adjoint `R` and an object `Y` with right dual `Y'`, `Y ⊗ Rⁿ N ≅ Rⁿ (L Y ⊗ N)`, naturally in `N`, if
the tensor products with `Y` and `L Y` preserve epimorphisms and the one with `L Y'` preserves
monomorphisms. The first two are then exact, since they are right adjoints. -/
def rightDerivedTensorIdentityIso (n : ℕ) :
    R.rightDerived n ⋙ tensorLeft Y ≅ tensorLeft (L.obj Y) ⋙ R.rightDerived n :=
  letI := L.mapExactPairing Y Y'
  haveI := ExactPairing.additive_tensorLeft Y Y'
  haveI := ExactPairing.preservesHomology_tensorLeft Y Y'
  haveI := ExactPairing.additive_tensorLeft (L.obj Y) (L.obj Y')
  haveI := ExactPairing.preservesHomology_tensorLeft (L.obj Y) (L.obj Y')
  haveI : (tensorLeft (L.obj Y)).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (tensorLeftAdjunction (L.obj Y) (L.obj Y'))
  R.rightDerivedCompIso (tensorLeft Y) (tensorLeft (L.obj Y)) R (adj.tensorIdentityIso Y Y') n

/-- In degree zero the tensor identity for right derived functors is the tensor identity for `R`,
compared along the canonical maps `R ⟶ R⁰`. -/
@[reassoc]
theorem whiskerLeft_toRightDerivedZero_app_comp_rightDerivedTensorIdentityIso_hom_app (N : C) :
    Y ◁ R.toRightDerivedZero.app N ≫ (adj.rightDerivedTensorIdentityIso Y Y' 0).hom.app N =
      (adj.tensorIdentityIso Y Y').hom.app N ≫ R.toRightDerivedZero.app (L.obj Y ⊗ N) := by
  let := L.mapExactPairing Y Y'
  have := ExactPairing.additive_tensorLeft Y Y'
  have := ExactPairing.preservesHomology_tensorLeft Y Y'
  have := ExactPairing.additive_tensorLeft (L.obj Y) (L.obj Y')
  have := ExactPairing.preservesHomology_tensorLeft (L.obj Y) (L.obj Y')
  have : (tensorLeft (L.obj Y)).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (tensorLeftAdjunction (L.obj Y) (L.obj Y'))
  -- `(tensorLeft Y).map` is `Y ◁ -` by definition.
  exact R.map_toRightDerivedZero_app_comp_rightDerivedCompIso_hom_app (tensorLeft Y)
    (tensorLeft (L.obj Y)) R (adj.tensorIdentityIso Y Y') N

/-- The tensor identity for right derived functors, computed on any injective resolution `I` of `N`:
it is the map on cohomology induced by the tensor identity `Y ⊗ R Iʲ ≅ R (L Y ⊗ Iʲ)`. The instance
arguments on additivity, homology and injective objects are needed to state this. They follow from
the others by `ExactPairing.additive_tensorLeft`, `ExactPairing.preservesHomology_tensorLeft` and
`Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms`. -/
theorem rightDerivedTensorIdentityIso_app_injectiveResolution [(tensorLeft Y).Additive]
    [(tensorLeft Y).PreservesHomology] [(tensorLeft (L.obj Y)).Additive]
    [(tensorLeft (L.obj Y)).PreservesHomology] [(tensorLeft (L.obj Y)).PreservesInjectiveObjects]
    {N : C} (I : InjectiveResolution N) (n : ℕ) :
    (adj.rightDerivedTensorIdentityIso Y Y' n).app N =
      (tensorLeft Y).mapIso (I.isoRightDerivedObj R n) ≪≫
        (((tensorLeft Y).mapHomologicalComplexCompHomologyFunctorIso _ n).app
          ((R.mapHomologicalComplex _).obj I.cocomplex)).symm ≪≫
        (HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n).mapIso
          ((Functor.mapHomologicalComplexCompIso (adj.tensorIdentityIso Y Y') _).app I.cocomplex ≪≫
            ((Functor.mapHomologicalComplexCompIso
              (Iso.refl (tensorLeft (L.obj Y) ⋙ R)) _).app I.cocomplex).symm) ≪≫
        (((tensorLeft (L.obj Y)).mapInjectiveResolution I).isoRightDerivedObj R n).symm :=
  R.rightDerivedCompIso_app_injectiveResolution (tensorLeft Y) (tensorLeft (L.obj Y)) R
    (adj.tensorIdentityIso Y Y') I n

variable {Y₁ Y₂ : D} (Y₁' Y₂' : D) [ExactPairing Y₁ Y₁'] [ExactPairing Y₂ Y₂']
  [(tensorLeft Y₁).PreservesEpimorphisms] [(tensorLeft (L.obj Y₁)).PreservesEpimorphisms]
  [(tensorLeft (L.obj Y₁')).PreservesMonomorphisms] [(tensorLeft Y₂).PreservesEpimorphisms]
  [(tensorLeft (L.obj Y₂)).PreservesEpimorphisms] [(tensorLeft (L.obj Y₂')).PreservesMonomorphisms]

/-- The derived tensor identity is natural in maps between objects of `D` with right duals
under the preservation assumptions on both pairs. -/
@[reassoc]
theorem whiskerRight_comp_rightDerivedTensorIdentityIso_hom_app (φ : Y₁ ⟶ Y₂) (n : ℕ) (N : C) :
    φ ▷ (R.rightDerived n).obj N ≫ (adj.rightDerivedTensorIdentityIso Y₂ Y₂' n).hom.app N =
      (adj.rightDerivedTensorIdentityIso Y₁ Y₁' n).hom.app N ≫
        (R.rightDerived n).map (L.map φ ▷ N) := by
  let := L.mapExactPairing Y₁ Y₁'
  let := L.mapExactPairing Y₂ Y₂'
  have := ExactPairing.additive_tensorLeft Y₁ Y₁'
  have := ExactPairing.preservesHomology_tensorLeft Y₁ Y₁'
  have := ExactPairing.additive_tensorLeft (L.obj Y₁) (L.obj Y₁')
  have := ExactPairing.preservesHomology_tensorLeft (L.obj Y₁) (L.obj Y₁')
  have := ExactPairing.additive_tensorLeft Y₂ Y₂'
  have := ExactPairing.preservesHomology_tensorLeft Y₂ Y₂'
  have := ExactPairing.additive_tensorLeft (L.obj Y₂) (L.obj Y₂')
  have := ExactPairing.preservesHomology_tensorLeft (L.obj Y₂) (L.obj Y₂')
  have : (tensorLeft (L.obj Y₁)).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (tensorLeftAdjunction (L.obj Y₁) (L.obj Y₁'))
  have : (tensorLeft (L.obj Y₂)).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (tensorLeftAdjunction (L.obj Y₂) (L.obj Y₂'))
  -- Each derived tensor identity is the rightDerivedCompIso for the ordinary tensor identity.
  -- The components of the maps of tensoringLeft are the two right whiskerings.
  exact R.app_rightDerived_obj_comp_rightDerivedCompIso_hom_app R (adj.tensorIdentityIso Y₁ Y₁')
    (adj.tensorIdentityIso Y₂ Y₂') ((tensoringLeft D).map φ) ((tensoringLeft C).map (L.map φ))
    (adj.tensorIdentityIso_naturality_left (W := Y₁') (W' := Y₂') φ) n N

end CategoryTheory.Adjunction
