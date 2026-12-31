/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DG.Functor.Decomposition
public import TauCeti.CategoryTheory.DG.Module.RestrictedYoneda
public import TauCeti.CategoryTheory.DG.Twisted.Envelope.Graded

/-!
# Yoneda on the pretriangulated DG envelope

A one-sided twisted complex `T` defines a right module on the original DG category by
`X ↦ Hom(ι X, T)`, where `ι` embeds the original category into its envelope. Its action on a
morphism of twisted complexes is postcomposition, in Keller's order. The graded decomposition of
the source reduces full faithfulness on Hom complexes to the restricted Yoneda comparison for
embedded objects.

## References

* V. Drinfeld, *DG quotients of DG categories*, Section 2.4.
* B. Keller, *On differential graded categories*, Section 4.5.
-/

public section

noncomputable section

open CategoryTheory Opposite CochainComplex.HomComplex

namespace TauCeti.DGPretriangulatedEnvelope

universe v

variable (R : Type v) [CommRing R] (C : Type v) [DGCategory R C]

/-- Yoneda on the envelope, restricted along the opposite of the embedding of the original
DG category. -/
-- The object projection reduces in the formula for an evaluated homogeneous morphism.
@[expose]
def yoneda :
    EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) (DGPretriangulatedEnvelope R C)
      (DGFunctor R Cᵒᵖ (CochainComplex (ModuleCat.{v} R) ℤ)) :=
  (embedding R C).dgRestrictedYoneda

variable {C}

/-- The right module action of a homogeneous base morphism is precomposition with its image
under the embedding. -/
@[simp]
theorem yoneda_obj_dgMap (T : DGPretriangulatedEnvelope R C) {X Y : C} {n : ℤ}
    (f : DGHom R n Y X) :
    ((yoneda R C).obj T).toEnrichedFunctor.dgMap n (X := op X) (Y := op Y) f =
      dgPrecomp R T n ((embedding R C).dgMap n f) :=
  (embedding R C).dgRestrictedRepresentable_dgMap T f

/-- Evaluation of the module of a twisted complex at `X` is the Hom complex from the embedded
object `X`. -/
@[simp]
theorem yoneda_obj_obj (T : DGPretriangulatedEnvelope R C) (X : C) :
    ((yoneda R C).obj T).toEnrichedFunctor.obj (op X) =
      dgHomComplex R ((embedding R C).obj X) T :=
  (rfl)

/-- The action of a morphism of twisted complexes on the modules is postcomposition in the
envelope, evaluated at the embedded object. -/
@[simp]
theorem dgApp_yoneda_dgMap {T U : DGPretriangulatedEnvelope R C} {n : ℤ}
    (f : DGHom R n T U) (X : C) :
    DGFunctor.dgApp R n (op X) ((yoneda R C).dgMap n f) =
      dgPostcomp R (op ((embedding R C).obj X)) n f := by
  exact (embedding R C).dgApp_dgRestrictedYoneda_dgMap f X

/-- The module of a single unshifted object is its original right representable. -/
def yonedaObjEmbeddingIso (X : C) :
    (dgYoneda R).obj X ≅ (yoneda R C).obj ((embedding R C).obj X) :=
  (embedding R C).dgRestrictedRepresentableIso X

/-- The representable comparison evaluates to the embedding's map on Hom complexes. -/
@[simp]
theorem yonedaObjEmbeddingIso_hom_app (X Y : C) :
    ForgetEnrichment.homOf (CochainComplex (ModuleCat.{v} R) ℤ)
      ((yonedaObjEmbeddingIso R X).hom.app (op Y)) =
      (cochainComplexToDGClosed R (ModuleCat.{v} R)).map ((embedding R C).map Y X) := by
  erw [yonedaObjEmbeddingIso, EnrichedFunctor.dgRestrictedRepresentableIso_hom]
  exact (embedding R C).dgRestrictedRepresentableHom_app X Y

/-- The representable comparison commutes with homogeneous maps between embedded objects. -/
theorem yonedaObjEmbeddingIso_naturality {X Y : C} {n : ℤ} (f : DGHom R n X Y) :
    dgComp R ((dgYoneda R).dgMap n f)
        (DGFunctor.homEquivDGCycles R _ _ (yonedaObjEmbeddingIso R Y).hom).val (add_zero n) =
      dgComp R (DGFunctor.homEquivDGCycles R _ _ (yonedaObjEmbeddingIso R X).hom).val
        ((yoneda R C).dgMap n ((embedding R C).dgMap n f)) (zero_add n) := by
  simpa only [yonedaObjEmbeddingIso, EnrichedFunctor.dgRestrictedRepresentableIso_hom,
    yoneda] using! (embedding R C).dgRestrictedRepresentableHom_naturality f

/-- Envelope Yoneda induces an isomorphism on every Hom complex of twisted objects. -/
instance isIso_yoneda_map (T U : DGPretriangulatedEnvelope R C) :
    IsIso ((yoneda R C).map T U) := by
  obtain ⟨p, s, h⟩ := T.obj.exists_sum_dgComp_eq_dgId R
  refine (yoneda R C).isIso_map_of_sum_dgComp_eq_dgId
    (X := fun i ↦ (embedding R C).obj (T.obj.obj.X i).obj)
    (d := fun i ↦ (T.obj.obj.X i).shift) p s ?_ fun i ↦
      (embedding R C).isIso_dgRestrictedYoneda_map_obj _ U
  simpa only [DGFullSubcategory.dgComp_eq, DGFullSubcategory.dgId_eq] using h

/-- The DG Yoneda functor on the pretriangulated envelope is quasi-fully faithful. -/
theorem isQuasiFullyFaithful_yoneda : (yoneda R C).IsQuasiFullyFaithful :=
  EnrichedFunctor.isQuasiFullyFaithful_of_isIso_map (isIso_yoneda_map R)

end TauCeti.DGPretriangulatedEnvelope
