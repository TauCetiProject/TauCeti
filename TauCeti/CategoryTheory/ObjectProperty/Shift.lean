/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.ObjectProperty.Shift
import Mathlib.CategoryTheory.Shift.Adjunction

/-!
# Shifts of objects and functors that commute with shifts

The image of the shift closure of a property of objects under a functor commuting with shifts is
the shift closure of the image (`CategoryTheory.ObjectProperty.map_shiftClosure`), and the image of
a property stable under shifts is stable under shifts
(`CategoryTheory.ObjectProperty.isStableUnderShift_map`). In particular, the essential image of a
functor commuting with shifts is stable under shifts
(`CategoryTheory.Functor.essImage_isStableUnderShift`). No fullness is needed, unlike for the
triangulated subcategory structure on the essential image of a full triangle functor. It is enough
that an adjoint of the functor commutes with shifts by an additive group.

## Main results

* `CategoryTheory.ObjectProperty.map_shiftClosure`: images commute with shift closures.
* `CategoryTheory.ObjectProperty.isStableUnderShift_map`: the image of a property stable under
  shifts is stable under shifts.
* `CategoryTheory.Functor.essImage_isStableUnderShift`: the essential image of a functor
  commuting with shifts is stable under shifts.
* `CategoryTheory.Adjunction.essImage_leftAdjoint_isStableUnderShift`,
  `CategoryTheory.Adjunction.essImage_rightAdjoint_isStableUnderShift`: the essential image of an
  adjoint of such a functor is stable under shifts.
* `CategoryTheory.ObjectProperty.ι_map_lift_commShiftIso_hom_app`: in the ambient category, the
  commutation of a corestriction `P.lift F hF` with the shifts is that of `F`.
* `CategoryTheory.Adjunction.bijective_map_comp_shift_map_counit`: for an adjunction whose left
  adjoint is the restriction of a functor `Φ` commuting with shifts to full subcategories stable
  under shifts, `Φ` followed by the shifted counit is a bijection on morphisms into shifts.
-/

public section

namespace CategoryTheory.ObjectProperty

variable {C D : Type*} [Category* C] [Category* D] {A : Type*} [AddMonoid A] [HasShift C A]
  [HasShift D A] (P : ObjectProperty C) (F : C ⥤ D) [F.CommShift A]

/-- The image of the shift closure is the shift closure of the image, for a functor that commutes
with the shifts. -/
theorem map_shiftClosure : (P.shiftClosure A).map F = (P.map F).shiftClosure A := by
  apply le_antisymm
  · rw [map_le_iff, shiftClosure_le_iff, ← map_le_iff]
    exact (P.map F).le_shiftClosure
  · rintro Y ⟨Z, a, i, hZ⟩
    obtain ⟨X, hX, ⟨e⟩⟩ := (P.prop_map_iff F Z).mp hZ
    exact (prop_map_iff _ _ _).mpr ⟨X⟦a⟧, ⟨X, a, Iso.refl _, hX⟩,
      ⟨(F.commShiftIso a).app X ≪≫ (shiftFunctor D a).mapIso e ≪≫ i.symm⟩⟩

/-- The image of a property stable under shifts by a functor commuting with shifts is stable under
shifts: if `P X` and `F.obj X ≅ Y`, then `P (X⟦a⟧)` and `F.obj (X⟦a⟧) ≅ (F.obj X)⟦a⟧ ≅ Y⟦a⟧`. -/
instance isStableUnderShift_map [P.IsStableUnderShift A] : (P.map F).IsStableUnderShift A where
  isStableUnderShiftBy a := ⟨by
    rintro Y ⟨X, hX, ⟨e⟩⟩
    exact ⟨X⟦a⟧, P.le_shift a X hX, ⟨(F.commShiftIso a).app X ≪≫ (shiftFunctor D a).mapIso e⟩⟩⟩

end CategoryTheory.ObjectProperty

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] {A : Type*} [AddMonoid A] [HasShift C A]
  [HasShift D A]

/-- The essential image of a functor commuting with shifts is stable under shifts: it is the image
of `⊤`, so this is the case `P = ⊤` of `CategoryTheory.ObjectProperty.isStableUnderShift_map`. -/
instance essImage_isStableUnderShift (F : C ⥤ D) [F.CommShift A] :
    F.essImage.IsStableUnderShift A := by
  rw [← ObjectProperty.map_top]
  infer_instance

end CategoryTheory.Functor

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category* C] [Category* D] {A : Type*} [AddGroup A] [HasShift C A]
  [HasShift D A] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)

include adj

/-- If a right adjoint commutes with shifts by an additive group, the essential image of its left
adjoint is stable under shifts. -/
theorem essImage_leftAdjoint_isStableUnderShift [G.CommShift A] :
    F.essImage.IsStableUnderShift A :=
  let _ := adj.leftAdjointCommShift A
  inferInstance

/-- If a left adjoint commutes with shifts by an additive group, the essential image of its right
adjoint is stable under shifts. -/
theorem essImage_rightAdjoint_isStableUnderShift [F.CommShift A] :
    G.essImage.IsStableUnderShift A :=
  let _ := adj.rightAdjointCommShift A
  inferInstance

end CategoryTheory.Adjunction

namespace CategoryTheory.ObjectProperty

variable {C E : Type*} [Category* C] [Category* E] {A : Type*} [AddMonoid A] [HasShift C A]
  [HasShift E A] (P : ObjectProperty C) [P.IsStableUnderShift A]

/-- In the ambient category, the commutation of the corestriction `P.lift F hF` with the shifts,
followed by that of the inclusion `P.ι`, is the commutation of `F` with the shifts. -/
@[reassoc]
lemma ι_map_lift_commShiftIso_hom_app (F : E ⥤ C) (hF : ∀ X, P (F.obj X)) [F.CommShift A]
    (X : E) (a : A) :
    P.ι.map (((P.lift F hF).commShiftIso a).hom.app X) ≫
        (P.ι.commShiftIso a).hom.app ((P.lift F hF).obj X) =
      (F.commShiftIso a).hom.app X := by
  have h := NatTrans.shift_app_comm (P.liftCompιIso F hF).hom a X
  simp only [Functor.commShiftIso_comp_hom_app, liftCompιIso, Iso.refl_hom, NatTrans.id_app,
    Functor.map_id, Category.id_comp] at h
  exact (Category.comp_id _).symm.trans h

end CategoryTheory.ObjectProperty

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category* C] [Category* D] {A : Type*} [AddGroup A] [HasShift C A]
  [HasShift D A] {Φ : C ⥤ D} [Φ.CommShift A] {P : ObjectProperty C} {P' : ObjectProperty D}
  [P.IsStableUnderShift A] [P'.IsStableUnderShift A]
  {hΦ : ∀ X : P.FullSubcategory, P' (Φ.obj X.obj)} {G : P'.FullSubcategory ⥤ P.FullSubcategory}

/-- Let `Φ` be a functor commuting with the shifts that restricts to a functor between full
subcategories `P` and `P'` stable under the shifts, and let `G` be a right adjoint of the
restriction. Then composing `Φ g` for `g : L ⟶ (G K)⟦n⟧` with the counit at `K`, shifted by `n`,
is a bijection `(L ⟶ (G K)⟦n⟧) ≃ (Φ L ⟶ K⟦n⟧)` of morphisms in the ambient categories. -/
theorem bijective_map_comp_shift_map_counit (adj : P'.lift (P.ι ⋙ Φ) hΦ ⊣ G)
    (L : P.FullSubcategory) (K : P'.FullSubcategory) (n : A) :
    Function.Bijective fun g : L.obj ⟶ (G.obj K).obj⟦n⟧ ↦
      Φ.map g ≫ (Φ.commShiftIso n).hom.app _ ≫ (P'.ι.map (adj.counit.app K))⟦n⟧' := by
  -- The right adjoint `G` commutes with the shift, compatibly with the adjunction, because the
  -- left adjoint does.
  let := adj.rightAdjointCommShift A
  have := adj.commShift_of_leftAdjoint A
  -- The bijection in the full subcategories: the inverse of the shift commutation of `G`, followed
  -- by the adjunction bijection.
  have e : (fun g : L ⟶ (G.obj K)⟦n⟧ ↦ (P'.lift (P.ι ⋙ Φ) hΦ).map g ≫
      ((P'.lift (P.ι ⋙ Φ) hΦ).commShiftIso n).hom.app (G.obj K) ≫ (adj.counit.app K)⟦n⟧') =
        ⇑((((G.commShiftIso n).app K).symm.homToEquiv).trans (adj.homEquiv _ _).symm) := by
    funext g
    have h := adj.commShiftIso_hom_app_counit_app_shift A n K
    simp only [Functor.commShiftIso_comp_hom_app, Category.assoc] at h
    simp only [Equiv.trans_apply, Iso.homToEquiv_apply, Iso.symm_hom, Iso.app_inv,
      homEquiv_counit, Functor.map_comp, Category.assoc, ← h, ← Functor.map_comp_assoc,
      Iso.inv_hom_id_app, Functor.map_id, Category.id_comp]
  have hR : Function.Bijective fun g : L ⟶ (G.obj K)⟦n⟧ ↦
      (P'.ι.map ((P'.lift (P.ι ⋙ Φ) hΦ).map g ≫
        ((P'.lift (P.ι ⋙ Φ) hΦ).commShiftIso n).hom.app (G.obj K) ≫ (adj.counit.app K)⟦n⟧') ≫
          (P'.ι.commShiftIso n).hom.app K : Φ.obj L.obj ⟶ K.obj⟦n⟧) :=
    ((P'.ι.commShiftIso n).app K).homToEquiv.bijective.comp
      ((P'.fullyFaithfulι.map_bijective _ _).comp (e ▸ Equiv.bijective _))
  refine (Function.Bijective.of_comp_iff _
    (((P.ι.commShiftIso n).app (G.obj K)).homToEquiv.bijective.comp
      (P.fullyFaithfulι.map_bijective L ((G.obj K)⟦n⟧)))).1 ?_
  refine (congrArg Function.Bijective (funext fun g ↦ ?_)).mpr hR
  simp only [Function.comp_apply, Iso.homToEquiv_apply, Iso.app_hom, Functor.map_comp,
    Category.assoc]
  have hn : P'.ι.map ((adj.counit.app K)⟦n⟧') ≫ (P'.ι.commShiftIso n).hom.app K =
      (P'.ι.commShiftIso n).hom.app ((P'.lift (P.ι ⋙ Φ) hΦ).obj (G.obj K)) ≫
        (P'.ι.map (adj.counit.app K))⟦n⟧' :=
    P'.ι.commShiftIso_hom_naturality _ n
  rw [hn, P'.ι_map_lift_commShiftIso_hom_app_assoc, Functor.commShiftIso_comp_hom_app,
    Category.assoc, ObjectProperty.ι_obj_lift_map, Functor.comp_map]
  -- The sides differ only in writing the object `G K` of the full subcategory as `P.ι.obj (G K)`
  -- or as `(G K).obj`, which agree by `ObjectProperty.ι_obj`; the dependent types of the counit
  -- block rewriting with it.
  rfl

end CategoryTheory.Adjunction
