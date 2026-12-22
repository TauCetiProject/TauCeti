/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import TauCeti.CategoryTheory.Abelian.RightDerived
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor

import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# The tensor identity for the right derived functors of a right adjoint

Let `L : D ⥤ C` be a monoidal functor with right adjoint `R`, and let `Y` be an object of `D` with
dual `Y'`. For `M : D` and `N : C`, morphisms `M ⟶ Y ⊗ R N` are morphisms `L Y' ⊗ L M ⟶ N`, and
these are morphisms `M ⟶ R (L Y ⊗ N)`. This gives the *tensor identity*

`Y ⊗ R N ≅ R (L Y ⊗ N)`,

natural in `N`. Suppose that the categories are abelian, that the tensor products with `Y` and `L Y`
preserve epimorphisms, and that the one with `L Y'` preserves monomorphisms. Then the same holds for
every right derived functor of `R`: `Y ⊗ Rⁿ N ≅ Rⁿ (L Y ⊗ N)`.
For the restriction functor `L` from representations of a group, or modules over a quantum group,
to those of a subgroup, `R` is induction, and this is the tensor identity for its cohomology.

## Main definitions

* `CategoryTheory.Adjunction.tensorIdentity`: the tensor identity.
* `CategoryTheory.Adjunction.rightDerivedTensorIdentity`: the tensor identity for the right derived
  functors.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.3.6 and I.4.8.
-/

public section

noncomputable section

open CategoryTheory.MonoidalCategory CategoryTheory.Limits

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {L : D ⥤ C} [L.Monoidal] {R : C ⥤ D} (adj : L ⊣ R) (Y Y' : D) [ExactPairing Y Y']

/-- **The tensor identity.** For a monoidal functor `L` with right adjoint `R` and an object `Y`
with dual `Y'`, `Y ⊗ R N ≅ R (L Y ⊗ N)`, naturally in `N`. It is the conjugate of the isomorphism
`L Y' ⊗ L M ≅ L (Y' ⊗ M)`. -/
def tensorIdentity : R ⋙ tensorLeft Y ≅ tensorLeft (L.obj Y) ⋙ R :=
  letI := L.mapExactPairing Y Y'
  conjugateIsoEquiv ((tensorLeftAdjunction Y Y').comp adj)
    (adj.comp (tensorLeftAdjunction (L.obj Y) (L.obj Y'))) (Functor.Monoidal.commTensorLeft L Y')

/-- The tensor identity `Y ⊗ R N ⟶ R (L Y ⊗ N)` is the transpose of the counit
`L (Y ⊗ R N) ≅ L Y ⊗ L (R N) ⟶ L Y ⊗ N`. In particular it does not depend on `Y'`. -/
theorem homEquiv_symm_tensorIdentity_hom_app (N : C) :
    (adj.homEquiv (Y ⊗ R.obj N) (L.obj Y ⊗ N)).symm ((adj.tensorIdentity Y Y').hom.app N) =
      Functor.OplaxMonoidal.δ L Y (R.obj N) ≫ L.obj Y ◁ adj.counit.app N := by
  let := L.mapExactPairing Y Y'
  let t := tensorLeftAdjunction (L.obj Y) (L.obj Y')
  -- Compare the transposes under the adjunction between the tensor products with `L Y'`, `L Y`.
  apply (t.homEquiv _ _).symm.injective
  have h := conjugateEquiv_counit ((tensorLeftAdjunction Y Y').comp adj) (adj.comp t)
    (Functor.Monoidal.commTensorLeft L Y').hom N
  have hn := t.counit.naturality (adj.counit.app N)
  rw [Adjunction.comp_counit_app, Adjunction.comp_counit_app] at h
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, Adjunction.homEquiv_counit,
    Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
  refine h.trans ?_
  rw [Functor.Monoidal.commTensorLeft_hom_app]
  -- Display the maps of the composite tensor functors as whiskerings.
  change Functor.LaxMonoidal.μ L Y' (Y ⊗ R.obj N) ≫
      L.map ((tensorLeftAdjunction Y Y').counit.app (R.obj N)) ≫ adj.counit.app N =
    L.obj Y' ◁ Functor.OplaxMonoidal.δ L Y (R.obj N) ≫
      L.obj Y' ◁ L.obj Y ◁ adj.counit.app N ≫ t.counit.app N
  rw [L.map_tensorLeftAdjunction_counit_app Y Y', Category.assoc, Category.assoc,
    Functor.Monoidal.μ_δ_assoc]
  exact congrArg (L.obj Y' ◁ Functor.OplaxMonoidal.δ L Y (R.obj N) ≫ ·) hn.symm

include Y' in
/-- The tensor product with an object that has a dual is a right adjoint, hence additive. -/
private theorem additive_tensorLeft [Abelian D] : (tensorLeft Y).Additive := by
  have := (tensorLeftAdjunction Y Y').isRightAdjoint
  have : PreservesLimitsOfSize.{0, 0} (tensorLeft Y) :=
    (tensorLeftAdjunction Y Y').rightAdjoint_preservesLimits
  exact Functor.additive_of_preserves_binary_products _

include Y' in
/-- The tensor product with an object that has a dual is a right adjoint, hence left exact. So it is
exact as soon as it preserves epimorphisms. -/
private theorem preservesHomology_tensorLeft [Abelian D] [(tensorLeft Y).Additive]
    [(tensorLeft Y).PreservesEpimorphisms] : (tensorLeft Y).PreservesHomology :=
  have : PreservesLimitsOfSize.{0, 0} (tensorLeft Y) :=
    (tensorLeftAdjunction Y Y').rightAdjoint_preservesLimits
  (tensorLeft Y).preservesHomology_of_preservesEpis_and_kernels

/-- **The tensor identity for right derived functors.** For a monoidal functor `L` with right
adjoint `R` and an object `Y` with dual `Y'`, `Y ⊗ Rⁿ N ≅ Rⁿ (L Y ⊗ N)`, naturally in `N`, if
the tensor products with `Y` and `L Y` preserve epimorphisms and the one with `L Y'` preserves
monomorphisms. The first two are then exact, since they are right adjoints. -/
def rightDerivedTensorIdentity [Abelian C] [Abelian D] [HasInjectiveResolutions C] [R.Additive]
    [(tensorLeft Y).PreservesEpimorphisms] [(tensorLeft (L.obj Y)).PreservesEpimorphisms]
    [(tensorLeft (L.obj Y')).PreservesMonomorphisms] (n : ℕ) :
    R.rightDerived n ⋙ tensorLeft Y ≅ tensorLeft (L.obj Y) ⋙ R.rightDerived n :=
  letI := L.mapExactPairing Y Y'
  haveI := additive_tensorLeft Y Y'
  haveI := preservesHomology_tensorLeft Y Y'
  haveI := additive_tensorLeft (L.obj Y) (L.obj Y')
  haveI := preservesHomology_tensorLeft (L.obj Y) (L.obj Y')
  haveI : (tensorLeft (L.obj Y)).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (tensorLeftAdjunction (L.obj Y) (L.obj Y'))
  R.rightDerivedCompIso (tensorLeft Y) (tensorLeft (L.obj Y)) R (adj.tensorIdentity Y Y') n

end CategoryTheory.Adjunction
