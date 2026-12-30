/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DG.Module.RestrictedYoneda
public import TauCeti.CategoryTheory.DG.Twisted.Envelope.Basic

/-!
# Yoneda on the pretriangulated DG envelope

A one-sided twisted complex `T` defines a right module on the original DG category by
`X ↦ Hom(ι X, T)`, where `ι` embeds the original category into its envelope. Its action on a
morphism of twisted complexes is postcomposition, in Keller's order.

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
  apply DGFunctor.dgHom_ext R
  rintro ⟨Z⟩
  erw [DGFunctor.dgApp_dgComp, DGFunctor.dgApp_dgComp,
    DGFunctor.dgApp_homEquivDGCycles_apply, DGFunctor.dgApp_homEquivDGCycles_apply,
    yonedaObjEmbeddingIso_hom_app, yonedaObjEmbeddingIso_hom_app,
    dgYoneda_dgMap, dgApp_dgPostcompHom, dgApp_yoneda_dgMap,
    dgComp_degree_zero_right, dgComp_degree_zero_left]
  refine Cochain.ext _ _ fun p q hpq ↦ ModuleCat.hom_ext (LinearMap.ext fun g ↦ ?_)
  erw [Cochain.comp_v _ _ (add_zero n) p q q hpq (add_zero q),
    Cochain.comp_v _ _ (zero_add n) p p q (add_zero p) hpq]
  erw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    dgClosedHom_cochainComplexToDGClosed_map_v, dgClosedHom_cochainComplexToDGClosed_map_v,
    dgPostcomp_v, dgPostcomp_v, ← EnrichedFunctor.dgMap_apply, ← EnrichedFunctor.dgMap_apply]
  rw [map_zsmul_unit]
  exact congrArg ((p * n).negOnePow • ·) ((embedding R C).dgMap_dgComp g f hpq)

/-- On a Hom complex from an embedded object into any one-sided twisted complex, envelope
Yoneda is an isomorphism. -/
instance isIso_yoneda_map_embedding (X : C) (T : DGPretriangulatedEnvelope R C) :
    IsIso ((yoneda R C).map ((embedding R C).obj X) T) :=
  (embedding R C).isIso_dgRestrictedYoneda_map_obj X T

end TauCeti.DGPretriangulatedEnvelope
