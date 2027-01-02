/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Equivalence
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.Preadditive.Biproducts

import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.FullSubcategory

/-!
# Full subcategories: lifts, successive restrictions, and basic API

This file collects general facts about the full subcategory of an object property, beyond those
in Mathlib's `Mathlib.CategoryTheory.ObjectProperty.FullSubcategory`.
The objects in the range of the inclusion are exactly those satisfying the property
(`CategoryTheory.ObjectProperty.range_fullSubcategory_obj`).

## Lifts through a full subcategory

* `CategoryTheory.ObjectProperty.lift_comp_ι`: a lift through a full subcategory, followed by the
  inclusion, is the original functor.
* `CategoryTheory.ObjectProperty.map_hom_of_comp_ι_eq`: a functor `G` with `G ⋙ P.ι = F` acts on
  morphisms as `F`, up to the identifications of the underlying objects.
* `CategoryTheory.ObjectProperty.isoWhiskerLeft_lift_trans`: a compatibility of isomorphisms of
  functors with comparisons of composites restricts to the lifts of these functors through full
  subcategories.
* `CategoryTheory.ObjectProperty.essSurj_lift_iff`: a lift of `F` through a full subcategory is
  essentially surjective exactly when the property is contained in the essential image of `F`.
* `CategoryTheory.ObjectProperty.preservesLimitsOfShape_lift`,
  `CategoryTheory.ObjectProperty.preservesColimitsOfShape_lift`: a lift of `F` through a full
  subcategory preserves the limits and colimits of every shape which `F` preserves. So it preserves
  finite limits and finite colimits if `F` does
  (`CategoryTheory.ObjectProperty.preservesFiniteLimits_lift`,
  `CategoryTheory.ObjectProperty.preservesFiniteColimits_lift`).

## Morphisms and instances

* `CategoryTheory.ObjectProperty.homMk_eta` and `CategoryTheory.ObjectProperty.homMk_comp`:
  `homMk` of the underlying morphism is the morphism itself, and `homMk` preserves composites.
* `CategoryTheory.ObjectProperty.mono_homMk`: `homMk` of a monomorphism of the ambient category is
  a monomorphism of the full subcategory.
* `CategoryTheory.ObjectProperty.FullSubcategory.isGroupoid`: a full subcategory of a groupoid is a
  groupoid, and `CategoryTheory.ObjectProperty.FullSubcategory.groupoid` equips it with the
  ambient inverses.
* `CategoryTheory.ObjectProperty.lift_linear`: a lift of a scalar-linear functor through a full
  subcategory is scalar-linear.
* `CategoryTheory.ObjectProperty.ιOfLE_additive`, `CategoryTheory.ObjectProperty.ιOfLE_linear`: the
  inclusion of a smaller property into a larger one is additive, and scalar-linear.
* `CategoryTheory.ObjectProperty.ιOfLE_preimage_hom`: the preimage of a morphism under that
  inclusion is the same morphism of the ambient category.
* `CategoryTheory.ObjectProperty.essImage_ιOfLE`: the essential image of that inclusion consists of
  the objects whose underlying object is isomorphic to one with the smaller property.
* `CategoryTheory.ObjectProperty.hasBinaryBiproducts_fullSubcategory`,
  `CategoryTheory.ObjectProperty.hasFiniteBiproducts_fullSubcategory`: a full subcategory closed
  under binary (resp. finite) products of a preadditive category with binary (resp. finite)
  biproducts has binary (resp. finite) biproducts.
* `CategoryTheory.ObjectProperty.exists_iso_biproduct_of_obj_iso`: if the underlying object of `X`
  is a biproduct of the underlying objects of a family in a full subcategory, then `X` is the
  biproduct of this family there. No closure of the property is needed.

## Successive restrictions

Restricting a category first to objects satisfying `P`, and then to those whose underlying
objects satisfy `Q`, is canonically equivalent to restricting to `P ⊓ Q`
(`CategoryTheory.ObjectProperty.iteratedFullSubcategoryEquivalence`). The comparison
leaves underlying objects and morphisms unchanged, commutes with the inclusions, and is
linear whenever the ambient category is linear. No closure under isomorphisms is needed.
The construction uses Mathlib's `ObjectProperty.lift` and `ObjectProperty.ιOfLE`.

For `h : P ≤ Q`, the inclusion `ιOfLE h` is, after such a comparison, the inclusion of
`P.inverseImage Q.ι` in `Q.FullSubcategory`
(`CategoryTheory.ObjectProperty.ιOfLE_eq_comp_inverseImage_ι`). So it preserves finite limits
(colimits) when that inclusion does (`CategoryTheory.ObjectProperty.preservesFiniteLimits_ιOfLE`,
`CategoryTheory.ObjectProperty.preservesFiniteColimits_ιOfLE`). It also preserves the limits and
colimits of every shape which the inclusion of `P.FullSubcategory` in `C` preserves
(`CategoryTheory.ObjectProperty.preservesLimitsOfShape_ιOfLE_of_ι`,
`CategoryTheory.ObjectProperty.preservesColimitsOfShape_ιOfLE_of_ι`), and so finite limits and
finite colimits if that inclusion does
(`CategoryTheory.ObjectProperty.preservesFiniteLimits_ιOfLE_of_ι`,
`CategoryTheory.ObjectProperty.preservesFiniteColimits_ιOfLE_of_ι`).
-/

public section

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] (P Q : ObjectProperty C)

/-- The objects satisfying `P` are exactly those in the range of the full-subcategory inclusion. -/
@[simp]
theorem range_fullSubcategory_obj : Set.range (FullSubcategory.obj : P.FullSubcategory → C) =
    {X | P X} := by
  ext X
  exact ⟨fun ⟨Y, h⟩ ↦ h ▸ Y.property, fun h ↦ ⟨⟨X, h⟩, rfl⟩⟩

/-- The strict image of the inclusion of a full subcategory recovers its defining property. -/
@[simp]
lemma ofObj_ι_obj : ofObj P.ι.obj = P :=
  le_antisymm ((ofObj_le_iff _ _).mpr P.prop_ι_obj) fun X hX ↦ ofObj_apply P.ι.obj ⟨X, hX⟩

/-- A full subcategory of a groupoid is a groupoid, without any closure condition on objects. -/
instance FullSubcategory.isGroupoid [IsGroupoid C] : IsGroupoid P.FullSubcategory :=
  isGroupoid_of_reflects_iso P.ι

/-- A full subcategory of a groupoid is a groupoid, whose inverses are the ambient inverses. -/
instance FullSubcategory.groupoid {G : Type*} [Groupoid G] (R : ObjectProperty G) :
    Groupoid R.FullSubcategory :=
  inferInstanceAs (Groupoid (InducedCategory G FullSubcategory.obj))

/-- The lift of a functor through a full subcategory, followed by the inclusion, is the original
functor. This is the equality form of Mathlib's isomorphism
`CategoryTheory.ObjectProperty.liftCompιIso`. Use it where an isomorphism does not suffice: to
rewrite a composite of functors, or to supply the hypothesis of
`CategoryTheory.ObjectProperty.map_hom_of_comp_ι_eq` for a functor defined as a lift. -/
theorem lift_comp_ι {E : Type*} [Category* E] (F : E ⥤ C) (hF : ∀ A, P (F.obj A)) :
    P.lift F hF ⋙ P.ι = F :=
  Functor.ext (P.ι_obj_lift_obj F hF) fun _ _ f ↦ by
    rw [Functor.comp_map, P.ι_obj_lift_map F hF f]
    simp

variable {P} in
/-- A functor `G` lifting `F` through a full subcategory, in the sense that `G ⋙ P.ι = F`, acts
on morphisms as `F`, up to the identifications `hA` and `hB` of the underlying objects. For
`G = P.lift F hF`, or a functor defined as such a lift, the hypothesis is `lift_comp_ι`. -/
theorem map_hom_of_comp_ι_eq {E : Type*} [Category* E] {F : E ⥤ C} {G : E ⥤ P.FullSubcategory}
    (hG : G ⋙ P.ι = F) {A B : E} (f : A ⟶ B) (hA : (G.obj A).obj = F.obj A)
    (hB : (G.obj B).obj = F.obj B) :
    (G.map f).hom = eqToHom hA ≫ F.map f ≫ eqToHom hB.symm := by
  simpa only [Functor.comp_map, Functor.comp_obj, ι_map, ι_obj] using Functor.congr_hom hG f

section LiftIso

variable {A A' B B' : Type*} [Category* A] [Category* A'] [Category* B] [Category* B']
  {P : ObjectProperty A} {Q : ObjectProperty A'} {P' : ObjectProperty B} {Q' : ObjectProperty B'}
  {T T₁ : A ⥤ A'} {T' T₁' : B ⥤ B'} {G : A ⥤ B} {G' : A' ⥤ B'}
  {hT : ∀ M : P.FullSubcategory, Q ((P.ι ⋙ T).obj M)}
  {hT₁ : ∀ M : P.FullSubcategory, Q ((P.ι ⋙ T₁).obj M)}
  {hT' : ∀ M : P'.FullSubcategory, Q' ((P'.ι ⋙ T').obj M)}
  {hT₁' : ∀ M : P'.FullSubcategory, Q' ((P'.ι ⋙ T₁').obj M)}
  {hG : ∀ M : P.FullSubcategory, P' ((P.ι ⋙ G).obj M)}
  {hG' : ∀ M : Q.FullSubcategory, Q' ((Q.ι ⋙ G').obj M)}

/-- **Compatibilities of natural isomorphisms restrict to full subcategories.** Let `β` and `β₁`
compare the composites of functors `T`, `T'` and of functors `T₁`, `T₁'` with `G` and `G'`, and let
the isomorphisms `α : T ≅ T₁` and `α' : T' ≅ T₁'` be compatible with them. The same compatibility
holds for all isomorphisms `b`, `b₁`, `a`, `a'` between the restrictions of these functors to full
subcategories which have the same underlying maps. -/
theorem isoWhiskerLeft_lift_trans {α : T ≅ T₁} {α' : T' ≅ T₁'}
    {β : G ⋙ T' ≅ T ⋙ G'} {β₁ : G ⋙ T₁' ≅ T₁ ⋙ G'}
    (h : Functor.isoWhiskerLeft G α' ≪≫ β₁ = β ≪≫ Functor.isoWhiskerRight α G')
    {a : Q.lift (P.ι ⋙ T) hT ≅ Q.lift (P.ι ⋙ T₁) hT₁}
    {a' : Q'.lift (P'.ι ⋙ T') hT' ≅ Q'.lift (P'.ι ⋙ T₁') hT₁'}
    {b : P'.lift (P.ι ⋙ G) hG ⋙ Q'.lift (P'.ι ⋙ T') hT' ≅
      Q.lift (P.ι ⋙ T) hT ⋙ Q'.lift (Q.ι ⋙ G') hG'}
    {b₁ : P'.lift (P.ι ⋙ G) hG ⋙ Q'.lift (P'.ι ⋙ T₁') hT₁' ≅
      Q.lift (P.ι ⋙ T₁) hT₁ ⋙ Q'.lift (Q.ι ⋙ G') hG'}
    (ha' : ∀ M, (a'.hom.app M).hom = α'.hom.app M.obj)
    (hb₁ : ∀ M, (b₁.hom.app M).hom = β₁.hom.app M.obj)
    (hb : ∀ M, (b.hom.app M).hom = β.hom.app M.obj)
    (ha : ∀ M, (a.hom.app M).hom = α.hom.app M.obj) :
    Functor.isoWhiskerLeft (P'.lift (P.ι ⋙ G) hG) a' ≪≫ b₁ =
      b ≪≫ Functor.isoWhiskerRight a (Q'.lift (Q.ι ⋙ G') hG') := by
  ext M : 4
  have h₁ := congrArg (fun i => i.hom.app M.obj) h
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    FullSubcategory.comp_hom] at h₁ ⊢
  rw [ha', hb₁, hb]
  -- The lift of `Q.ι ⋙ G'` acts on a morphism as `G'` on the underlying map, by
  -- `ObjectProperty.ι_obj_lift_map`.
  exact h₁.trans (congrArg (β.hom.app M.obj ≫ G'.map ·) (ha M).symm)

end LiftIso

/-- The lift of a functor through a full subcategory is essentially surjective exactly when every
object satisfying the property lies in the essential image of the original functor. -/
theorem essSurj_lift_iff {E : Type*} [Category* E] (F : E ⥤ C) (hF : ∀ A, P (F.obj A)) :
    (P.lift F hF).EssSurj ↔ P ≤ F.essImage := by
  refine ⟨fun _ Y hY ↦ ?_, fun hPF ↦ ⟨fun Y ↦ ?_⟩⟩
  · exact ⟨_, ⟨P.ι.mapIso ((P.lift F hF).objObjPreimageIso ⟨Y, hY⟩)⟩⟩
  · obtain ⟨A, ⟨e⟩⟩ := hPF _ Y.property
    exact ⟨A, ⟨P.isoMk e⟩⟩

-- The underlying map of a morphism in the dual category has its endpoints exchanged.
attribute [to_dual self (reorder := X Y)] InducedCategory.Hom
attribute [to_dual self] homMk hom_ext

variable {P} in
/-- A morphism of a full subcategory is `homMk` of its underlying morphism. -/
@[simp]
theorem homMk_eta {X Y : P.FullSubcategory} (f : X ⟶ Y) : homMk f.hom = f :=
  rfl

variable {P} in
/-- `homMk` of a composite is the composite of the `homMk`s. This is useful when `homMk (· ≫ ·)`
appears under a functor. -/
theorem homMk_comp {X Y Z : P.FullSubcategory} (f : X.obj ⟶ Y.obj) (g : Y.obj ⟶ Z.obj) :
    homMk (f ≫ g) = homMk f ≫ homMk g :=
  rfl

variable {P} in
/-- A morphism of a full subcategory is a monomorphism as soon as it is one in the ambient
category. -/
instance mono_homMk {X Y : P.FullSubcategory} (f : X.obj ⟶ Y.obj) [Mono f] : Mono (homMk f) :=
  P.ι.mono_of_mono_map (by simpa only [ι_map, homMk_hom] using (inferInstance : Mono f))

/-- Two successive full-subcategory restrictions agree with restriction to the intersection.
The comparison and its inverse leave the underlying objects and morphisms unchanged. -/
-- The object and functor data are exposed so that morphisms, including the identity
-- lineators for restricted actions, have definitionally the same endpoints in both presentations.
@[expose]
def iteratedFullSubcategoryEquivalence :
    (Q.inverseImage P.ι).FullSubcategory ≌ (P ⊓ Q).FullSubcategory where
  functor := (P ⊓ Q).lift ((Q.inverseImage P.ι).ι ⋙ P.ι)
    (fun X => ⟨X.obj.property, X.property⟩)
  inverse := (Q.inverseImage P.ι).lift (ιOfLE (P := P ⊓ Q) inf_le_left)
    (fun X => X.property.2)
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- Flattening the successive restrictions leaves the underlying object unchanged. -/
@[simp]
lemma iteratedFullSubcategoryEquivalence_functor_obj_obj
    (X : (Q.inverseImage P.ι).FullSubcategory) :
    ((P.iteratedFullSubcategoryEquivalence Q).functor.obj X).obj = X.obj.obj :=
  rfl

/-- Flattening the successive restrictions leaves the underlying morphism unchanged. -/
@[simp]
lemma iteratedFullSubcategoryEquivalence_functor_map_hom
    {X Y : (Q.inverseImage P.ι).FullSubcategory} (f : X ⟶ Y) :
    ((P.iteratedFullSubcategoryEquivalence Q).functor.map f).hom = f.hom.hom :=
  rfl

/-- Nesting an intersection object recovers its object in the first full subcategory. -/
@[simp]
lemma iteratedFullSubcategoryEquivalence_inverse_obj_obj
    (X : (P ⊓ Q).FullSubcategory) :
    ((P.iteratedFullSubcategoryEquivalence Q).inverse.obj X).obj =
      (ιOfLE (P := P ⊓ Q) inf_le_left).obj X :=
  rfl

/-- Nesting an intersection morphism recovers its morphism in the first full subcategory. -/
@[simp]
lemma iteratedFullSubcategoryEquivalence_inverse_map_hom
    {X Y : (P ⊓ Q).FullSubcategory} (f : X ⟶ Y) :
    ((P.iteratedFullSubcategoryEquivalence Q).inverse.map f).hom =
      (ιOfLE (P := P ⊓ Q) inf_le_left).map f :=
  rfl

/-- The forward comparison commutes with inclusion in the ambient category. -/
lemma iteratedFullSubcategoryEquivalence_functor_comp_ι :
    (P.iteratedFullSubcategoryEquivalence Q).functor ⋙ (P ⊓ Q).ι =
      (Q.inverseImage P.ι).ι ⋙ P.ι :=
  rfl

/-- The inverse comparison commutes with inclusion in the first full subcategory. -/
lemma iteratedFullSubcategoryEquivalence_inverse_comp_ι :
    (P.iteratedFullSubcategoryEquivalence Q).inverse ⋙ (Q.inverseImage P.ι).ι =
      ιOfLE (P := P ⊓ Q) inf_le_left :=
  rfl

/-- The unit comparison is the identity on the underlying object. -/
@[simp]
lemma iteratedFullSubcategoryEquivalence_unitIso_hom_app_hom_hom
    (X : (Q.inverseImage P.ι).FullSubcategory) :
    ((P.iteratedFullSubcategoryEquivalence Q).unitIso.hom.app X).hom.hom = 𝟙 X.obj.obj :=
  rfl

/-- The counit comparison is the identity on the underlying object. -/
@[simp]
lemma iteratedFullSubcategoryEquivalence_counitIso_hom_app_hom
    (X : (P ⊓ Q).FullSubcategory) :
    ((P.iteratedFullSubcategoryEquivalence Q).counitIso.hom.app X).hom = 𝟙 X.obj :=
  rfl

/-- The inverse unit comparison is the identity on the underlying object. -/
@[simp]
lemma iteratedFullSubcategoryEquivalence_unitIso_inv_app_hom_hom
    (X : (Q.inverseImage P.ι).FullSubcategory) :
    ((P.iteratedFullSubcategoryEquivalence Q).unitIso.inv.app X).hom.hom = 𝟙 X.obj.obj :=
  rfl

/-- The inverse counit comparison is the identity on the underlying object. -/
@[simp]
lemma iteratedFullSubcategoryEquivalence_counitIso_inv_app_hom
    (X : (P ⊓ Q).FullSubcategory) :
    ((P.iteratedFullSubcategoryEquivalence Q).counitIso.inv.app X).hom = 𝟙 X.obj :=
  rfl

/-- The preimage of a morphism under the inclusion of a smaller full subcategory is the same
morphism of the ambient category. -/
@[simp]
lemma ιOfLE_preimage_hom {P Q : ObjectProperty C} (h : P ≤ Q) {X Y : P.FullSubcategory}
    (f : (ιOfLE h).obj X ⟶ (ιOfLE h).obj Y) : ((ιOfLE h).preimage f).hom = f.hom :=
  congrArg (·.hom) ((ιOfLE h).map_preimage f)

/-- For `h : P ≤ Q`, the essential image of the inclusion `ιOfLE h` consists of the objects whose
underlying object is isomorphic to one satisfying `P`. -/
lemma essImage_ιOfLE {P Q : ObjectProperty C} (h : P ≤ Q) :
    (ιOfLE h).essImage = P.isoClosure.inverseImage Q.ι := by
  rw [← essImage_ι]
  -- `ιOfLE h` is by definition the lift of `P.ι` through `Q.FullSubcategory`
  exact Q.essImage_lift P.ι fun X ↦ h _ X.property

section Exactness

open Limits

section Lift

variable {E : Type*} [Category* E] (F : E ⥤ C) (hF : ∀ A, P (F.obj A))

/-- A lift of `F` through a full subcategory preserves the limits of shape `J` which `F`
preserves, since the inclusion reflects them. -/
instance preservesLimitsOfShape_lift (J : Type*) [Category* J] [PreservesLimitsOfShape J F] :
    PreservesLimitsOfShape J (P.lift F hF) :=
  have := preservesLimitsOfShape_of_natIso (J := J) (P.liftCompιIso F hF).symm
  preservesLimitsOfShape_of_reflects_of_preserves _ P.ι

/-- A lift of `F` through a full subcategory preserves the colimits of shape `J` which `F`
preserves, since the inclusion reflects them. -/
instance preservesColimitsOfShape_lift (J : Type*) [Category* J] [PreservesColimitsOfShape J F] :
    PreservesColimitsOfShape J (P.lift F hF) :=
  have := preservesColimitsOfShape_of_natIso (J := J) (P.liftCompιIso F hF).symm
  preservesColimitsOfShape_of_reflects_of_preserves _ P.ι

/-- A lift through a full subcategory of a functor that preserves finite limits preserves them. -/
instance preservesFiniteLimits_lift [PreservesFiniteLimits F] :
    PreservesFiniteLimits (P.lift F hF) :=
  ⟨fun _ _ _ ↦ inferInstance⟩

/-- A lift through a full subcategory of a functor that preserves finite colimits preserves
them. -/
instance preservesFiniteColimits_lift [PreservesFiniteColimits F] :
    PreservesFiniteColimits (P.lift F hF) :=
  ⟨fun _ _ _ ↦ inferInstance⟩

end Lift

variable {P Q}

/-- For `h : P ≤ Q`, the inclusion `ιOfLE h` of `P.FullSubcategory` in `Q.FullSubcategory` is the
inclusion of `P.inverseImage Q.ι`, after the equivalence of `P.FullSubcategory` with the full
subcategory of `Q.FullSubcategory` on the objects in `P`. -/
lemma ιOfLE_eq_comp_inverseImage_ι (h : P ≤ Q) :
    ιOfLE h = (fullSubcategoryCongr (inf_eq_right.2 h)).inverse ⋙
      (Q.iteratedFullSubcategoryEquivalence P).inverse ⋙ (P.inverseImage Q.ι).ι :=
  (rfl)

/-- For `h : P ≤ Q`, the inclusion `ιOfLE h` preserves finite limits when the inclusion of
`P.inverseImage Q.ι` in `Q.FullSubcategory` does. -/
instance preservesFiniteLimits_ιOfLE (h : P ≤ Q) [PreservesFiniteLimits (P.inverseImage Q.ι).ι] :
    PreservesFiniteLimits (ιOfLE h) := by
  rw [ιOfLE_eq_comp_inverseImage_ι h]
  infer_instance

/-- For `h : P ≤ Q`, the inclusion `ιOfLE h` preserves finite colimits when the inclusion of
`P.inverseImage Q.ι` in `Q.FullSubcategory` does. -/
instance preservesFiniteColimits_ιOfLE (h : P ≤ Q)
    [PreservesFiniteColimits (P.inverseImage Q.ι).ι] : PreservesFiniteColimits (ιOfLE h) := by
  rw [ιOfLE_eq_comp_inverseImage_ι h]
  infer_instance

/-- For `h : P ≤ Q`, the inclusion `ιOfLE h` preserves the limits of shape `J` which the inclusion
of `P.FullSubcategory` in the ambient category preserves. -/
instance preservesLimitsOfShape_ιOfLE_of_ι (h : P ≤ Q) (J : Type*) [Category* J]
    [PreservesLimitsOfShape J P.ι] : PreservesLimitsOfShape J (ιOfLE h) :=
  -- `ιOfLE h` is by definition the lift of `P.ι` through `Q.FullSubcategory`
  inferInstanceAs (PreservesLimitsOfShape J (Q.lift P.ι fun X ↦ h _ X.property))

/-- For `h : P ≤ Q`, the inclusion `ιOfLE h` preserves the colimits of shape `J` which the inclusion
of `P.FullSubcategory` in the ambient category preserves. -/
instance preservesColimitsOfShape_ιOfLE_of_ι (h : P ≤ Q) (J : Type*) [Category* J]
    [PreservesColimitsOfShape J P.ι] : PreservesColimitsOfShape J (ιOfLE h) :=
  -- `ιOfLE h` is by definition the lift of `P.ι` through `Q.FullSubcategory`
  inferInstanceAs (PreservesColimitsOfShape J (Q.lift P.ι fun X ↦ h _ X.property))

/-- For `h : P ≤ Q`, the inclusion `ιOfLE h` preserves finite limits when the inclusion of
`P.FullSubcategory` in the ambient category does. -/
instance preservesFiniteLimits_ιOfLE_of_ι (h : P ≤ Q) [PreservesFiniteLimits P.ι] :
    PreservesFiniteLimits (ιOfLE h) :=
  ⟨fun _ _ _ ↦ inferInstance⟩

/-- For `h : P ≤ Q`, the inclusion `ιOfLE h` preserves finite colimits when the inclusion of
`P.FullSubcategory` in the ambient category does. -/
instance preservesFiniteColimits_ιOfLE_of_ι (h : P ≤ Q) [PreservesFiniteColimits P.ι] :
    PreservesFiniteColimits (ιOfLE h) :=
  ⟨fun _ _ _ ↦ inferInstance⟩

end Exactness

section Linear

variable [Preadditive C]

variable {P Q} in
/-- The inclusion of a smaller object property into a larger one is an additive functor: followed
by the faithful additive inclusion of the larger one, it is the additive inclusion of the smaller
one. -/
instance ιOfLE_additive (h : P ≤ Q) : (ιOfLE h).Additive :=
  have := Functor.additive_of_iso (ιOfLECompιIso h).symm
  Functor.additive_of_comp_faithful _ Q.ι

/-- The comparison between successive restrictions and the intersection is additive. -/
instance iteratedFullSubcategoryEquivalence_functor_additive :
    (P.iteratedFullSubcategoryEquivalence Q).functor.Additive :=
  inferInstanceAs ((P ⊓ Q).lift ((Q.inverseImage P.ι).ι ⋙ P.ι) _).Additive

/-- A lift through a full subcategory of a scalar-linear functor is scalar-linear. -/
instance lift_linear (R : Type*) [Semiring R] [Linear R C] {E : Type*} [Category* E]
    [Preadditive E] [Linear R E] (F : E ⥤ C) [F.Linear R] (hF : ∀ X, P (F.obj X)) :
    (P.lift F hF).Linear R where
  map_smul f r := hom_ext _ (F.map_smul r f)

variable {P Q} in
/-- The inclusion of a smaller object property into a larger one is scalar-linear. -/
instance ιOfLE_linear (R : Type*) [Semiring R] [Linear R C] (h : P ≤ Q) : (ιOfLE h).Linear R where
  map_smul f r := hom_ext _ (P.ι.map_smul r f)

/-- The comparison between successive restrictions and the intersection is scalar-linear. -/
instance iteratedFullSubcategoryEquivalence_functor_linear (R : Type*) [Semiring R]
    [Linear R C] : (P.iteratedFullSubcategoryEquivalence Q).functor.Linear R :=
  inferInstanceAs (((P ⊓ Q).lift ((Q.inverseImage P.ι).ι ⋙ P.ι) _).Linear R)

end Linear

section Biproducts

open Limits

variable {P} in
/-- If the underlying object of `X` is a biproduct in `C` of the underlying objects of a family `T`
in a full subcategory, then `T` has a biproduct there, which is isomorphic to `X`. The property
defining the subcategory need not be closed under products. -/
theorem exists_iso_biproduct_of_obj_iso [HasZeroMorphisms C] {ι : Type*}
    (T : ι → P.FullSubcategory) [HasBiproduct fun i ↦ (T i).obj] {X : P.FullSubcategory}
    (e : X.obj ≅ ⨁ fun i ↦ (T i).obj) : ∃ _ : HasBiproduct T, Nonempty (X ≅ ⨁ T) := by
  classical
  let b : Bicone T :=
    { pt := X
      π := fun i ↦ homMk (e.hom ≫ biproduct.π (fun i ↦ (T i).obj) i)
      ι := fun i ↦ homMk (biproduct.ι (fun i ↦ (T i).obj) i ≫ e.inv)
      ι_π := fun i j ↦ by
        ext
        by_cases hij : i = j
        · subst hij
          simp
        · simp [hij, biproduct.ι_π_ne _ hij] }
  have hb : b.IsBilimit :=
    { isLimit := isLimitOfIsLimitFanMkObj P.ι T b.π <|
        (biproduct.isLimit fun i ↦ (T i).obj).ofIsoLimit (Cone.ext e.symm (by simp [b]))
      isColimit := isColimitOfIsColimitCofanMkObj P.ι T b.ι <|
        (biproduct.isColimit fun i ↦ (T i).obj).ofIsoColimit (Cocone.ext e.symm (by simp [b])) }
  have := HasBiproduct.mk ⟨b, hb⟩
  exact ⟨this, ⟨biproduct.uniqueUpToIso T hb⟩⟩

variable [Preadditive C]

-- Assume `HasBinaryBiproducts C` / `HasFiniteBiproducts C` rather than `HasBinaryProducts C` /
-- `HasFiniteProducts C`: in a preadditive category the two are equivalent, and querying
-- `Has*Products` on `ModuleCat.{?v, u} R` before `?v` is known collapses `?v := u` through
-- Mathlib's universe-monomorphic `ModuleCat.hasLimits'`.

/-- A full subcategory of a preadditive category with binary biproducts, closed under binary
products, has binary biproducts. -/
instance hasBinaryBiproducts_fullSubcategory [HasBinaryBiproducts C]
    [P.IsClosedUnderBinaryProducts] :
    HasBinaryBiproducts P.FullSubcategory :=
  .of_hasBinaryProducts

/-- A full subcategory of a preadditive category with finite biproducts, closed under finite
products, has finite biproducts. -/
instance hasFiniteBiproducts_fullSubcategory [HasFiniteBiproducts C]
    [P.IsClosedUnderFiniteProducts] :
    HasFiniteBiproducts P.FullSubcategory :=
  .of_hasFiniteProducts

end Biproducts

end CategoryTheory.ObjectProperty
