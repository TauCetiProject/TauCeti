/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DG.SubcategoryHomotopy
public import TauCeti.CategoryTheory.DG.Twisted.QuasiEquivalence

/-!
# The pretriangulated DG envelope

The pretriangulated envelope of a DG category is the full DG subcategory of its one-sided
twisted complexes. The embedding sends an object to the one-term complex in shift zero, and
is an isomorphism on Hom complexes. Taking degree-zero cohomology identifies this envelope
with the full triangulated subcategory of one-sided objects in the homotopy category of all
twisted complexes. This comparison intertwines the DG functor on envelopes with the
triangulated functor on one-sided objects.

## References

* A. I. Bondal and M. M. Kapranov, *Enhanced triangulated categories*, Section 1.
* V. Drinfeld, *DG quotients of DG categories*, Section 2.4.
-/

public section

open CategoryTheory

namespace TauCeti

universe v u u'

variable (R : Type v) [CommRing R] (C : Type u) [DGCategory R C]

/-- The pretriangulated DG envelope, with the ambient Hom complexes between one-sided twisted
complexes. -/
abbrev DGPretriangulatedEnvelope :=
  DGFullSubcategory
    (DGTwistedObject.IsOneSided (R := R) (E := DGShiftClosure C))

namespace DGPretriangulatedEnvelope

noncomputable section

/-- The embedding into the pretriangulated envelope sends each object to its shift-zero
one-term complex with zero twist. -/
def embedding : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C
    (DGPretriangulatedEnvelope R C) :=
  let F := ((DGShiftClosure.ι R).comp _ (DGAdditiveClosure.embedding R)).comp _
    (DGTwistedObject.embedding R)
  { obj X := ⟨F.obj X, by
      simp only [F, EnrichedFunctor.comp_obj, DGTwistedObject.embedding_obj]
      exact DGTwistedObject.isOneSided_ofObj _⟩
    map X Y := F.map X Y
    map_id X := F.map_id X
    map_comp X Y Z := F.map_comp X Y Z }

/-- The underlying twisted complex of an embedded object has one term and zero twist. -/
@[simp]
theorem embedding_obj_obj (X : C) :
    ((embedding R C).obj X).obj =
      DGTwistedObject.ofObj R
        ((DGAdditiveClosure.embedding R).obj ((DGShiftClosure.ι R).obj X)) := by
  simp only [embedding, EnrichedFunctor.comp_obj, DGTwistedObject.embedding_obj]

/-- After inclusion into all twisted complexes, the embedding is the composite of the
shift, additive and zero-twist embeddings. -/
theorem embedding_comp_inclusion :
    (embedding R C).comp _ (DGFullSubcategory.inclusion (R := R)) =
      ((DGShiftClosure.ι R).comp _ (DGAdditiveClosure.embedding R)).comp _
        (DGTwistedObject.embedding R) := by
  apply EnrichedFunctor.ext _ fun X ↦ by
    simp only [EnrichedFunctor.comp_obj, DGFullSubcategory.inclusion_obj,
      embedding_obj_obj, DGTwistedObject.embedding_obj]
  intro X Y
  simp only [EnrichedFunctor.comp_map, DGFullSubcategory.inclusion_map]
  -- The two transports come from the full subcategory inclusion and the object equality.
  erw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- The embedding induces an isomorphism on each Hom complex. -/
instance isIso_embedding_map (X Y : C) : IsIso ((embedding R C).map X Y) := by
  dsimp only [embedding, EnrichedFunctor.comp]
  infer_instance

/-- The homotopy category of the DG envelope identifies with the triangulated full subcategory
of one-sided objects in the homotopy category of twisted complexes. -/
def homotopyCategoryEquivalence :
    DGHomotopyCategory R (DGPretriangulatedEnvelope R C) ≌
      (DGTwistedObject.oneSided R C).FullSubcategory :=
  DGFullSubcategory.homotopyCategoryEquivalence (DGTwistedObject.oneSided_of_iff (R := R) (C := C))

/-- The equivalence on homotopy categories is compatible with the inclusions into the
homotopy category of all twisted complexes. -/
def homotopyCategoryEquivalenceCompInclusionIso :
    (homotopyCategoryEquivalence R C).functor ⋙ (DGTwistedObject.oneSided R C).ι ≅
      (DGFullSubcategory.inclusion (R := R)
        (P := DGTwistedObject.IsOneSided (R := R) (E := DGShiftClosure C))).mapDGHomotopyCategory :=
  DGFullSubcategory.homotopyCategoryEquivalenceCompInclusionIso
    (DGTwistedObject.oneSided_of_iff (R := R) (C := C))

end

end DGPretriangulatedEnvelope

end TauCeti

namespace CategoryTheory.EnrichedFunctor

open TauCeti

variable {R : Type v} [CommRing R] {C : Type u} {D : Type u'}
  [DGCategory R C] [DGCategory R D]

noncomputable section

variable (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D)

/-- A DG functor induces a DG functor on the pretriangulated envelopes by applying it to
the terms and twisting entries of each one-sided complex. -/
def mapDGPretriangulatedEnvelope :
    EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ)
      (DGPretriangulatedEnvelope R C) (DGPretriangulatedEnvelope R D) :=
  DGFullSubcategory.restrict R F.mapDGTwistedComplex fun _ h ↦
    h.map (G := F.mapDGShiftClosure)

/-- The map on envelopes acts on the underlying twisted complexes by the map on all twisted
complexes. -/
@[simp]
theorem mapDGPretriangulatedEnvelope_obj_obj (X : DGPretriangulatedEnvelope R C) :
    (F.mapDGPretriangulatedEnvelope.obj X).obj = F.mapDGTwistedComplex.obj X.obj :=
  (rfl)

/-- The map on envelopes commutes with their inclusions into all twisted complexes. -/
theorem mapDGPretriangulatedEnvelope_comp_inclusion :
    F.mapDGPretriangulatedEnvelope.comp _ (DGFullSubcategory.inclusion (R := R)) =
      (DGFullSubcategory.inclusion (R := R)).comp _ F.mapDGTwistedComplex :=
  DGFullSubcategory.restrict_comp_inclusion _ _ _

/-- The homotopy category of the induced DG functor on envelopes corresponds to the
triangulated functor on one-sided objects. -/
def mapDGPretriangulatedEnvelopeHomotopyIso :
    F.mapDGPretriangulatedEnvelope.mapDGHomotopyCategory ⋙
      (DGPretriangulatedEnvelope.homotopyCategoryEquivalence R D).functor ≅
    (DGPretriangulatedEnvelope.homotopyCategoryEquivalence R C).functor ⋙ F.mapOneSided := by
  let sourceEquivalence := DGPretriangulatedEnvelope.homotopyCategoryEquivalence R C
  let G := F.mapDGPretriangulatedEnvelope
  let I := DGFullSubcategory.inclusion (R := R)
    (P := DGTwistedObject.IsOneSided (R := R) (E := DGShiftClosure C))
  let J := (DGTwistedObject.oneSided R D).ι
  let H := F.mapDGTwistedComplex.mapDGHomotopyCategory
  -- Compare both composites in the ambient homotopy category, then lift the isomorphism.
  apply Functor.fullyFaithfulCancelRight J
  exact Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft G.mapDGHomotopyCategory
      (DGPretriangulatedEnvelope.homotopyCategoryEquivalenceCompInclusionIso R D) ≪≫
    (G.mapDGHomotopyCategoryCompIso _).symm ≪≫
    eqToIso (congrArg (fun F ↦ F.mapDGHomotopyCategory)
      F.mapDGPretriangulatedEnvelope_comp_inclusion) ≪≫
    I.mapDGHomotopyCategoryCompIso F.mapDGTwistedComplex ≪≫
    Functor.isoWhiskerRight
      (DGPretriangulatedEnvelope.homotopyCategoryEquivalenceCompInclusionIso R C).symm H ≪≫
    Functor.associator sourceEquivalence.functor (DGTwistedObject.oneSided R C).ι H ≪≫
    Functor.isoWhiskerLeft sourceEquivalence.functor
      ((DGTwistedObject.oneSided R D).liftCompιIso _ _).symm ≪≫
    (Functor.associator sourceEquivalence.functor F.mapOneSided J).symm

/-- A quasi-equivalence induces an equivalence on the homotopy categories of the DG
pretriangulated envelopes. -/
theorem IsQuasiEquivalence.isEquivalence_mapDGPretriangulatedEnvelope
    {F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D}
    (hF : F.IsQuasiEquivalence) :
    F.mapDGPretriangulatedEnvelope.mapDGHomotopyCategory.IsEquivalence := by
  have := hF.isEquivalence_mapOneSided
  have := Functor.isEquivalence_of_iso F.mapDGPretriangulatedEnvelopeHomotopyIso.symm
  exact Functor.isEquivalence_of_comp_right _
    (DGPretriangulatedEnvelope.homotopyCategoryEquivalence R D).functor

end

end CategoryTheory.EnrichedFunctor
