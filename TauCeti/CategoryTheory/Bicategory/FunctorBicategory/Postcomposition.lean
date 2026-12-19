/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Postcomposition
public import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Precomposition
import TauCeti.CategoryTheory.Bicategory.Functor.Prelax

/-!
# Postcomposition on bicategories of pseudofunctors

Postcomposition by `H : B ⥤ᵖ C` acts on pseudofunctors, strong transformations and
modifications. The construction `H.postcomposition A` packages these operations as a
pseudofunctor `(A ⥤ᵖ B) ⥤ᵖ (A ⥤ᵖ C)`. Its unit and composition comparisons are the
invertible modifications `H.whiskerRightId` and `H.whiskerRightComp`, with components given
by `H.mapId` and `H.mapComp`.

This follows the packaging of `Pseudofunctor.precomposition`, using
`Pseudofunctor.whiskerRight` and `Pseudofunctor.whiskerRight₂` from the transformation API
and Mathlib's bicategory of pseudofunctors, strong transformations, and modifications.

For a strictly unitary pseudofunctor `H : StrictlyUnitaryPseudofunctor B C`,
postcomposition and precomposition
on the identity pseudofunctors agree heterogeneously on the identity strong transformation
and the identity adjoint equivalence, and postcomposing a unitor-flanked isomorphism reduces
to the mapped isomorphism flanked by unitors after inserting the two `mapComp`
comparisons. The mapped identity equivalence includes both `mapId` and `mapComp` in
its unit and counit components.

## References

* Niles Johnson and Donald Yau, *2-Dimensional Categories*, Oxford University Press (2021),
  for the bicategory of pseudofunctors and postcomposition.
-/

public section

namespace CategoryTheory.Pseudofunctor

open Bicategory StrongTrans

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

variable {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C]
  (H : B ⥤ᵖ C)

/-- Postcomposition by a pseudofunctor, including its action on strong transformations and
modifications and its unit and composition coherence. -/
-- Exposed so the dependent formulas for maps and comparison cells are well-typed.
@[expose] def postcomposition (A : Type u₁) [Bicategory.{w₁, v₁} A] :
    (A ⥤ᵖ B) ⥤ᵖ (A ⥤ᵖ C) where
  obj F := F.comp H
  map η := H.whiskerRight η
  map₂ m := H.whiskerRight₂ m
  map₂_id := H.whiskerRightHomFunctor.map_id
  map₂_comp m n := H.whiskerRightHomFunctor.map_comp m n
  mapId F := H.whiskerRightId F
  mapComp η θ := H.whiskerRightComp η θ
  map₂_whisker_left η m n α := by
    ext a
    simp only [whiskerRight₂_as_app, homCategory_comp_as_app, whiskerLeft_as_app,
      whiskerRightComp_hom_as_app, whiskerRightComp_inv_as_app]
    exact H.map₂_whisker_left (η.app a) (α.as.app a)
  map₂_whisker_right m η := by
    ext a
    simp only [whiskerRight₂_as_app, homCategory_comp_as_app, whiskerRight_as_app,
      whiskerRightComp_hom_as_app, whiskerRightComp_inv_as_app]
    exact H.map₂_whisker_right (m.as.app a) (η.app a)
  map₂_associator η θ ι := by
    ext a
    simp only [whiskerRight₂_as_app, homCategory_comp_as_app, whiskerRight_as_app,
      whiskerLeft_as_app, whiskerRightComp_hom_as_app, whiskerRightComp_inv_as_app,
      associator_hom_as_app]
    exact H.map₂_associator (η.app a) (θ.app a) (ι.app a)
  map₂_left_unitor η := by
    ext a
    simp only [whiskerRight₂_as_app, homCategory_comp_as_app, whiskerRight_as_app,
      whiskerRightComp_hom_as_app, whiskerRightId_hom_as_app, leftUnitor_hom_as_app]
    exact H.map₂_left_unitor (η.app a)
  map₂_right_unitor η := by
    ext a
    simp only [whiskerRight₂_as_app, homCategory_comp_as_app, whiskerLeft_as_app,
      whiskerRightComp_hom_as_app, whiskerRightId_hom_as_app, rightUnitor_hom_as_app]
    exact H.map₂_right_unitor (η.app a)

@[simp]
theorem postcomposition_obj (A : Type u₁) [Bicategory.{w₁, v₁} A] (F : A ⥤ᵖ B) :
    (H.postcomposition A).obj F = F.comp H :=
  (rfl)

@[simp]
theorem postcomposition_map (A : Type u₁) [Bicategory.{w₁, v₁} A] {F G : A ⥤ᵖ B} (η : F ⟶ G) :
    (H.postcomposition A).map η = H.whiskerRight η :=
  (rfl)

@[simp]
theorem postcomposition_map₂ (A : Type u₁) [Bicategory.{w₁, v₁} A] {F G : A ⥤ᵖ B}
    {η θ : F ⟶ G} (m : η ⟶ θ) :
    (H.postcomposition A).map₂ m = H.whiskerRight₂ m :=
  (rfl)

@[simp]
theorem postcomposition_mapId (A : Type u₁) [Bicategory.{w₁, v₁} A] (F : A ⥤ᵖ B) :
    (H.postcomposition A).mapId F = H.whiskerRightId F :=
  (rfl)

@[simp]
theorem postcomposition_mapComp (A : Type u₁) [Bicategory.{w₁, v₁} A] {F G K : A ⥤ᵖ B}
    (η : F ⟶ G) (θ : G ⟶ K) :
    (H.postcomposition A).mapComp η θ = H.whiskerRightComp η θ :=
  (rfl)

/-- Postcomposition by the identity is the identity on the full functor bicategory. -/
@[simp]
theorem id_postcomposition (A : Type u₁) [Bicategory.{w₁, v₁} A] :
    (Pseudofunctor.id B).postcomposition A = Pseudofunctor.id (A ⥤ᵖ B) := by
  refine Pseudofunctor.hext ?_ ?_ ?_
  · refine PrelaxFunctor.hext (fun F ↦ comp_id F) (fun η ↦ id_whiskerRight_heq η) ?_
    intro F G η θ m
    refine StrongTrans.modification_hext (comp_id F) (comp_id G)
      (id_whiskerRight_heq η) (id_whiskerRight_heq θ) fun a ↦ ?_
    simp only [postcomposition_map₂, whiskerRight₂_as_app]
    rfl
  · intro F
    refine StrongTrans.iso_hext (comp_id F) (comp_id F)
      (id_whiskerRight_heq (𝟙 F))
      (congr_arg_heq (fun K : A ⥤ᵖ B ↦ 𝟙 K) (comp_id F)) fun a ↦ ?_
    simp only [postcomposition_mapId, whiskerRightId_hom_as_app]
    rfl
  · intro F G K η θ
    refine StrongTrans.iso_hext (comp_id F) (comp_id K) (id_whiskerRight_heq (η ≫ θ))
      (Bicategory.comp_heq (comp_id F) (comp_id G) (comp_id K)
        (id_whiskerRight_heq η) (id_whiskerRight_heq θ)) fun a ↦ ?_
    simp only [postcomposition_mapComp, whiskerRightComp_hom_as_app]
    rfl

/-- Successive postcomposition agrees with postcomposition by the composite, including
its identity and composition comparison modifications. -/
@[simp]
theorem comp_postcomposition {D : Type*} [Bicategory D] (K : C ⥤ᵖ D)
    (A : Type u₁) [Bicategory.{w₁, v₁} A] :
    (H.comp K).postcomposition A = (H.postcomposition A).comp (K.postcomposition A) := by
  refine Pseudofunctor.hext ?_ ?_ ?_
  · refine PrelaxFunctor.hext (fun F ↦ (comp_assoc F H K).symm)
      (fun η ↦ comp_whiskerRight_heq H K η) ?_
    intro F G η θ m
    refine StrongTrans.modification_hext (comp_assoc F H K).symm (comp_assoc G H K).symm
      (comp_whiskerRight_heq H K η) (comp_whiskerRight_heq H K θ) fun a ↦ ?_
    simp only [comp_map₂, postcomposition_map₂, whiskerRight₂_as_app]
    have h := K.whiskerRight₂_as_app (H.whiskerRight₂ m) a
    rw [H.whiskerRight₂_as_app m a] at h
    exact heq_of_eq h.symm
  · intro F
    refine StrongTrans.iso_hext (comp_assoc F H K).symm (comp_assoc F H K).symm
      (comp_whiskerRight_heq H K (𝟙 F))
      (congr_arg_heq (fun L : A ⥤ᵖ D ↦ 𝟙 L) (comp_assoc F H K).symm) fun a ↦ ?_
    simp only [comp_mapId_hom, homCategory_comp_as_app]
    simp only [postcomposition_mapId, postcomposition_map₂, whiskerRightId_hom_as_app,
      whiskerRight₂_as_app]
    rfl
  · intro F G L η θ
    refine StrongTrans.iso_hext (comp_assoc F H K).symm (comp_assoc L H K).symm
      (comp_whiskerRight_heq H K (η ≫ θ))
      (Bicategory.comp_heq (comp_assoc F H K).symm (comp_assoc G H K).symm
        (comp_assoc L H K).symm (comp_whiskerRight_heq H K η)
        (comp_whiskerRight_heq H K θ)) fun a ↦ ?_
    simp only [comp_mapComp_hom, homCategory_comp_as_app]
    simp only [postcomposition_mapComp, postcomposition_map₂, whiskerRightComp_hom_as_app,
      whiskerRight₂_as_app]
    rfl

/-- The unit component of a postcomposed adjoint equivalence retains the identity
and composition comparisons of the postcomposing pseudofunctor. -/
theorem postcomposition_mapEquivalence_unit_hom_as_app
    {A : Type u₁} [Bicategory.{w₁, v₁} A] {F G : A ⥤ᵖ B}
    (e : F ≌ G) (a : A) :
    ((H.postcomposition A).mapEquivalence e).unit.hom.as.app a =
      (H.mapId (F.obj a)).inv ≫ H.map₂ (e.unit.hom.as.app a) ≫
        (H.mapComp (e.hom.app a) (e.inv.app a)).hom := by
  simp only [mapEquivalence_unit, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
    homCategory_comp_as_app]
  simp only [postcomposition_mapId, postcomposition_map₂,
    postcomposition_mapComp, whiskerRightId_inv_as_app, whiskerRight₂_as_app,
    whiskerRightComp_hom_as_app]
  rfl

/-- The counit component of a postcomposed adjoint equivalence retains the composition
and identity comparisons of the postcomposing pseudofunctor. -/
theorem postcomposition_mapEquivalence_counit_hom_as_app
    {A : Type u₁} [Bicategory.{w₁, v₁} A] {F G : A ⥤ᵖ B}
    (e : F ≌ G) (a : A) :
    ((H.postcomposition A).mapEquivalence e).counit.hom.as.app a =
      (H.mapComp (e.inv.app a) (e.hom.app a)).inv ≫ H.map₂ (e.counit.hom.as.app a) ≫
        (H.mapId (G.obj a)).hom := by
  simp only [mapEquivalence_counit, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
    homCategory_comp_as_app]
  simp only [postcomposition_mapId, postcomposition_map₂,
    postcomposition_mapComp, whiskerRightId_hom_as_app, whiskerRight₂_as_app,
    whiskerRightComp_inv_as_app]
  rfl

end CategoryTheory.Pseudofunctor

namespace CategoryTheory.StrictlyUnitaryPseudofunctor

open Bicategory Pseudofunctor Pseudofunctor.StrongTrans

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]
  (H : StrictlyUnitaryPseudofunctor B C)

/-- Postcomposing and precomposing the identity adjoint equivalence along a strictly unitary
pseudofunctor
agree heterogeneously. -/
theorem postcomposition_mapEquivalence_id_heq_precomposition_mapEquivalence_id :
    HEq ((H.toPseudofunctor.postcomposition B).mapEquivalence
          (Bicategory.Equivalence.id (Pseudofunctor.id B)))
      ((H.toPseudofunctor.precomposition C).mapEquivalence
        (Bicategory.Equivalence.id (Pseudofunctor.id C))) := by
  have heq : (Pseudofunctor.id B).comp H.toPseudofunctor =
      H.toPseudofunctor.comp (Pseudofunctor.id C) :=
    (Pseudofunctor.id_comp H.toPseudofunctor).trans (Pseudofunctor.comp_id H.toPseudofunctor).symm
  refine Bicategory.Equivalence.hext heq heq
    H.whiskerRight_id_heq_whiskerLeft_id H.whiskerRight_id_heq_whiskerLeft_id ?_ ?_
  · refine StrongTrans.iso_hext heq heq (congr_arg_heq (fun K : B ⥤ᵖ C ↦ 𝟙 K) heq)
      (Bicategory.comp_heq heq heq heq H.whiskerRight_id_heq_whiskerLeft_id
        H.whiskerRight_id_heq_whiskerLeft_id)
      fun a ↦ ?_
    simp only [postcomposition_mapEquivalence_unit_hom_as_app,
      precomposition_mapEquivalence_unit_hom_as_app]
    exact H.mapId_inv_comp_map₂_rightUnitor_inv_comp_mapComp_hom_heq a
  · refine StrongTrans.iso_hext heq heq
      (Bicategory.comp_heq heq heq heq H.whiskerRight_id_heq_whiskerLeft_id
        H.whiskerRight_id_heq_whiskerLeft_id)
      (congr_arg_heq (fun K : B ⥤ᵖ C ↦ 𝟙 K) heq) fun a ↦ ?_
    simp only [postcomposition_mapEquivalence_counit_hom_as_app,
      precomposition_mapEquivalence_counit_hom_as_app]
    exact H.mapComp_inv_comp_map₂_rightUnitor_hom_comp_mapId_hom_heq a

end CategoryTheory.StrictlyUnitaryPseudofunctor
