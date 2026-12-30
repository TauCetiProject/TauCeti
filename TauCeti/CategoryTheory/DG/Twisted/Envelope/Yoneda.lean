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

open CategoryTheory Opposite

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
  (embedding R C).dgRestrictedYonedaObjIso X

/-- The representable comparison evaluates to the embedding's map on Hom complexes. -/
@[simp]
theorem yonedaObjEmbeddingIso_hom_app (X Y : C) :
    ForgetEnrichment.homOf (CochainComplex (ModuleCat.{v} R) ℤ)
      ((yonedaObjEmbeddingIso R X).hom.app (op Y)) =
      (cochainComplexToDGClosed R (ModuleCat.{v} R)).map ((embedding R C).map Y X) :=
  (embedding R C).dgRestrictedYonedaObjIso_hom_app X Y

/-- On a Hom complex from an embedded object into any one-sided twisted complex, envelope
Yoneda is an isomorphism. -/
instance isIso_yoneda_map_embedding (X : C) (T : DGPretriangulatedEnvelope R C) :
    IsIso ((yoneda R C).map ((embedding R C).obj X) T) :=
  (embedding R C).isIso_dgRestrictedYoneda_map_obj X T

end TauCeti.DGPretriangulatedEnvelope
