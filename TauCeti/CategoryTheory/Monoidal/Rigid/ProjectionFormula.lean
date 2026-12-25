/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor

/-!
# The tensor identity for the right adjoint of a monoidal functor

Let `L : D ⥤ C` be a monoidal functor with right adjoint `R`, and let `Y` be an object of `D` with
right dual `Y'`. For `M : D` and `N : C`, morphisms `M ⟶ Y ⊗ R N` are morphisms `L Y' ⊗ L M ⟶ N`,
and these are morphisms `M ⟶ R (L Y ⊗ N)`. This gives the *tensor identity*, or *projection
formula*,

`Y ⊗ R N ≅ R (L Y ⊗ N)`,

natural in `N`. For pullback and direct image of sheaves of modules along a morphism of schemes and
a finite locally free sheaf `Y`, it is
`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pushforwardTensorLeftIso`.

## Main definitions

* `CategoryTheory.Adjunction.tensorIdentityIso`: the tensor identity.

## Main results

* `CategoryTheory.Adjunction.homEquiv_symm_tensorIdentityIso_hom_app`: the tensor identity is the
  transpose of `L (Y ⊗ R N) ≅ L Y ⊗ L (R N) ⟶ L Y ⊗ N`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.3.6.
* The construction and the proof of the transpose formula generalize
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pushforwardTensorLeftIso` in
  `TauCeti/AlgebraicGeometry/VectorBundle/ProjectionFormula.lean`, whose canonical comparison
  follows
  [QPainleve's projection formula](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/VectorBundle/ProjectionFormula.lean)
  (Apache-2.0).
-/

public section

noncomputable section

open CategoryTheory.MonoidalCategory

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {L : D ⥤ C} [L.Monoidal] {R : C ⥤ D} (adj : L ⊣ R) (Y Y' : D) [ExactPairing Y Y']

/-- **The tensor identity.** For a monoidal functor `L` with right adjoint `R` and an object `Y`
with right dual `Y'`, `Y ⊗ R N ≅ R (L Y ⊗ N)`, naturally in `N`. It is the conjugate of the
isomorphism `L Y' ⊗ L M ≅ L (Y' ⊗ M)`. -/
def tensorIdentityIso : R ⋙ tensorLeft Y ≅ tensorLeft (L.obj Y) ⋙ R :=
  letI := L.mapExactPairing Y Y'
  conjugateIsoEquiv ((tensorLeftAdjunction Y Y').comp adj)
    (adj.comp (tensorLeftAdjunction (L.obj Y) (L.obj Y'))) (Functor.Monoidal.commTensorLeft L Y')

/-- The tensor identity `Y ⊗ R N ⟶ R (L Y ⊗ N)` is the transpose of the counit
`L (Y ⊗ R N) ≅ L Y ⊗ L (R N) ⟶ L Y ⊗ N`. In particular it does not depend on the right dual
`Y'`. -/
@[simp]
theorem homEquiv_symm_tensorIdentityIso_hom_app (N : C) :
    (adj.homEquiv (Y ⊗ R.obj N) (L.obj Y ⊗ N)).symm ((adj.tensorIdentityIso Y Y').hom.app N) =
      Functor.OplaxMonoidal.δ L Y (R.obj N) ≫ L.obj Y ◁ adj.counit.app N := by
  let := L.mapExactPairing Y Y'
  let t := tensorLeftAdjunction (L.obj Y) (L.obj Y')
  -- Compare the transposes under the adjunction between the tensor products with `L Y'`, `L Y`.
  apply (t.homEquiv _ _).symm.injective
  have h := conjugateEquiv_counit ((tensorLeftAdjunction Y Y').comp adj) (adj.comp t)
    (Functor.Monoidal.commTensorLeft L Y').hom N
  have hn := t.counit.naturality (adj.counit.app N)
  rw [Adjunction.comp_counit_app, Adjunction.comp_counit_app,
    Functor.Monoidal.commTensorLeft_hom_app] at h
  rw [tensorIdentityIso, conjugateIsoEquiv_apply_hom, Adjunction.homEquiv_counit,
    Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, Functor.map_comp, Functor.map_comp,
    Category.assoc, Category.assoc]
  refine h.trans ?_
  dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map,
    curriedTensor_obj_obj, curriedTensor_obj_map] at hn ⊢
  rw [L.map_tensorLeftAdjunction_counit_app Y Y', Category.assoc, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, hn]

end CategoryTheory.Adjunction
