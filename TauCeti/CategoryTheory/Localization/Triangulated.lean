/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Localization.Triangulated
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import TauCeti.CategoryTheory.Shift.CommShift.Localization
import TauCeti.CategoryTheory.Localization.Preadditive

/-!
# Triangulated localizations: equivalences and induced functors

An equivalence of categories `F : C ⥤ D` is a localization functor for the class of
isomorphisms of `C`. This class admits a left calculus of fractions, and, when `C` is
pretriangulated, it is compatible with the triangulation. Consequently Mathlib's construction
`CategoryTheory.Triangulated.Localization.pretriangulated` applies to `F`: if `D` is
preadditive with a zero object and carries a shift by `ℤ` by additive functors, and `F` is
additive and commutes with the shifts, then `D` is pretriangulated, with
distinguished triangles the triangles isomorphic to images of distinguished triangles of `C`,
`F` is a triangle functor, and `D` is triangulated as soon as `C` is
(`CategoryTheory.Triangulated.Localization.isTriangulated`).

This is the transport used for homotopy categories that are identified with the stable
category of a Frobenius exact category: Happel's triangulation of the stable category is
transported along the identification, after the shift of the homotopy category has been
matched with stable suspension.

A localizer morphism whose underlying functor is a triangle functor induces a functor between
triangulated localizations of its source and target; this induced functor is again a triangle
functor. Comparison functors between Verdier quotients arise this way.

Likewise, a bifunctor on triangulated localizations that lifts a bifunctor which is a triangle
functor in one variable is a triangle functor in that variable. For example, the tensor product of a
localized monoidal category is exact in each variable if the original tensor product is.

## Main results

* `TauCeti.instHasLeftCalculusOfFractionsIsomorphisms`: the isomorphisms admit a left calculus
  of fractions.
* `TauCeti.instIsCompatibleWithShiftIsomorphisms`: the isomorphisms are compatible with every
  shift by an additive group.
* `TauCeti.instIsCompatibleWithTriangulationIsomorphisms`: in a pretriangulated category, the
  isomorphisms are compatible with the triangulation.
* `TauCeti.instIsLocalizationIsomorphisms`: an equivalence is a localization functor for the
  isomorphisms of its source.
* `CategoryTheory.Triangulated.Localization.exists_isTriangulated`: a preadditive structure on the
  target of a localization functor `L` extends to a pretriangulated structure for which `L` is a
  triangle functor, if the class of morphisms has a calculus of left fractions, is stable under
  finite products and is compatible with the triangulation.
* `CategoryTheory.LocalizerMorphism.isTriangulated_localizedFunctor`: the functor induced on
  triangulated localizations by a localizer morphism whose underlying functor is a triangle
  functor is a triangle functor.
* `CategoryTheory.LocalizerMorphism.isTriangulated_essImage_comp`: if this induced functor is fully
  faithful, its essential image is a triangulated subcategory.
* `CategoryTheory.Functor.isTriangulated_obj_of_localization` and
  `CategoryTheory.Functor.isTriangulated_flip_obj_of_localization`: exactness of a localized
  bifunctor in each variable.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

variable {C : Type*} [Category* C]

/-- The isomorphisms of a category admit a left calculus of fractions: a right fraction
`s⁻¹ ≫ f` with `s` an isomorphism is the left fraction `(inv s ≫ f) ≫ (𝟙)⁻¹`. -/
instance instHasLeftCalculusOfFractionsIsomorphisms :
    (MorphismProperty.isomorphisms C).HasLeftCalculusOfFractions where
  exists_leftFraction _ _ φ :=
    have := φ.hs
    ⟨MorphismProperty.LeftFraction.mk (inv φ.s ≫ φ.f) (𝟙 _)
      (MorphismProperty.isomorphisms.infer_property _), by simp⟩
  ext _ _ _ f₁ f₂ s hs h :=
    have := hs
    ⟨_, 𝟙 _, MorphismProperty.isomorphisms.infer_property _, by
      simpa using (cancel_epi s).1 h⟩

/-- An equivalence of categories is a localization functor for the isomorphisms of its source. -/
instance instIsLocalizationIsomorphisms {D : Type*} [Category* D] (F : C ⥤ D) [F.IsEquivalence] :
    F.IsLocalization (MorphismProperty.isomorphisms C) :=
  Functor.IsLocalization.of_isEquivalence F _ le_rfl

/-- The isomorphisms of a category are compatible with every shift by an additive group: a
morphism is an isomorphism exactly when its shift is. -/
instance instIsCompatibleWithShiftIsomorphisms (A : Type*) [AddGroup A] [HasShift C A] :
    (MorphismProperty.isomorphisms C).IsCompatibleWithShift A where
  condition a := by
    ext X Y f
    exact isIso_iff_of_reflects_iso f (shiftFunctor C a)

variable [HasShift C ℤ] [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

/-- In a pretriangulated category, the isomorphisms are compatible with the triangulation: a
morphism of distinguished triangles whose first two components are isomorphisms can be
completed by an isomorphism. -/
instance instIsCompatibleWithTriangulationIsomorphisms :
    (MorphismProperty.isomorphisms C).IsCompatibleWithTriangulation where
  compatible_with_triangulation T₁ T₂ hT₁ hT₂ a b ha hb comm := by
    obtain ⟨c, hc₂, hc₃⟩ :=
      complete_distinguished_triangle_morphism T₁ T₂ hT₁ hT₂ a b comm
    exact ⟨c, isIso₃_of_isIso₁₂ (Triangle.homMk _ _ a b c comm hc₂ hc₃) hT₁ hT₂ ha hb, hc₂, hc₃⟩

end TauCeti

namespace CategoryTheory.Triangulated.Localization

open Limits CategoryTheory.Localization

variable {C D : Type*} [Category* C] [Category* D] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (L : C ⥤ D) (W : MorphismProperty C)
  [L.IsLocalization W] [W.HasLeftCalculusOfFractions] [W.IsCompatibleWithTriangulation]
  [W.IsStableUnderFiniteProducts]

include W in
/-- Let `L : C ⥤ D` be a localization functor at a class of morphisms that has a calculus of left
fractions, is stable under finite products and is compatible with the triangulation. Let `D` have a
preadditive structure. Then `D` has a shift and a pretriangulated structure for which `L` is a
triangle functor. This is used in proofs of statements that do not mention a triangulation of
`D`. -/
theorem exists_isTriangulated [Preadditive D] :
    ∃ (_ : HasShift D ℤ) (_ : L.CommShift ℤ) (_ : HasZeroObject D)
      (_ : ∀ n : ℤ, (shiftFunctor D n).Additive) (_ : Pretriangulated D), L.IsTriangulated := by
  have := additive_of_isStableUnderFiniteProducts L W
  let := HasShift.localized L W ℤ
  let := Functor.CommShift.localized L W ℤ
  have : HasZeroObject D := L.hasZeroObject_of_additive
  have (n : ℤ) : (shiftFunctor D n).Additive := by
    rw [functor_additive_iff L W]
    exact Functor.additive_of_iso (L.commShiftIso n)
  let := pretriangulated L W
  exact ⟨_, _, inferInstance, inferInstance, _, inferInstance⟩

end CategoryTheory.Triangulated.Localization

namespace CategoryTheory.LocalizerMorphism

open Limits

variable {C₁ C₂ D₁ D₂ : Type*} [Category* C₁] [Category* C₂] [Category* D₁] [Category* D₂]
  [HasZeroObject C₁] [HasZeroObject C₂] [HasZeroObject D₁] [HasZeroObject D₂]
  [Preadditive C₁] [Preadditive C₂] [Preadditive D₁] [Preadditive D₂]
  [HasShift C₁ ℤ] [HasShift C₂ ℤ] [HasShift D₁ ℤ] [HasShift D₂ ℤ]
  [∀ n : ℤ, (shiftFunctor C₁ n).Additive] [∀ n : ℤ, (shiftFunctor C₂ n).Additive]
  [∀ n : ℤ, (shiftFunctor D₁ n).Additive] [∀ n : ℤ, (shiftFunctor D₂ n).Additive]
  [Pretriangulated C₁] [Pretriangulated C₂] [Pretriangulated D₁] [Pretriangulated D₂]

section LocalizedFunctor

variable {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂}
  [W₁.IsCompatibleWithShift ℤ] [W₂.IsCompatibleWithShift ℤ] [W₁.HasLeftCalculusOfFractions]
  (Φ : LocalizerMorphism W₁ W₂) [Φ.functor.CommShift ℤ] [Φ.functor.IsTriangulated]
  (L₁ : C₁ ⥤ D₁) [L₁.IsLocalization W₁] [L₁.CommShift ℤ] [L₁.IsTriangulated]
  (L₂ : C₂ ⥤ D₂) [L₂.IsLocalization W₂] [L₂.CommShift ℤ] [L₂.IsTriangulated]

/-- The functor induced on triangulated localizations by a localizer morphism whose underlying
functor is a triangle functor is itself a triangle functor. -/
instance isTriangulated_localizedFunctor : (Φ.localizedFunctor L₁ L₂).IsTriangulated := by
  have := Localization.essSurj_mapArrow L₁ W₁
  have := Φ.natTransCommShift_hom (M := ℤ) L₁ L₂ (Φ.localizedFunctor L₁ L₂) (CatCommSq.iso ..)
  exact Functor.isTriangulated_of_precomp_iso (CatCommSq.iso Φ.functor L₁ L₂ _).symm

end LocalizedFunctor

/-- Let `Φ` be a localizer morphism whose underlying functor is a triangle functor, and which
induces a fully faithful functor on the localizations. Then the objects isomorphic to the image in
`D₂` of an object of `C₁` form a triangulated subcategory of `D₂`. -/
theorem isTriangulated_essImage_comp {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂}
    [W₁.IsCompatibleWithTriangulation] [W₁.HasLeftCalculusOfFractions]
    (Φ : LocalizerMorphism W₁ W₂) [Φ.functor.CommShift ℤ] [Φ.functor.IsTriangulated]
    [Φ.IsLocalizedFullyFaithful]
    (L₂ : C₂ ⥤ D₂) [L₂.IsLocalization W₂] [L₂.CommShift ℤ] [L₂.IsTriangulated] :
    ObjectProperty.IsTriangulated (Φ.functor ⋙ L₂).essImage := by
  rw [Functor.essImage_eq_of_natIso (CatCommSq.iso Φ.functor W₁.Q L₂ (Φ.localizedFunctor W₁.Q L₂)),
    Functor.essImage_comp_of_essSurj]
  infer_instance

end CategoryTheory.LocalizerMorphism

namespace CategoryTheory.Functor

open Limits Localization

section

variable {C D D' E : Type*} [Category* C] [Category* D] [Category* D'] [Category* E]
  [HasZeroObject C] [HasZeroObject D] [HasZeroObject E] [Preadditive C] [Preadditive D]
  [Preadditive E] [HasShift C ℤ] [HasShift D ℤ] [HasShift E ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated C] [Pretriangulated D]
  [Pretriangulated E]

/-- Exactness of the functors `H.obj Y` of a bifunctor `H` can be checked after replacing `Y` by an
isomorphic object and precomposing with a triangulated localization functor. -/
private lemma isTriangulated_obj_of_iso (L : C ⥤ D) [L.CommShift ℤ] [L.IsTriangulated]
    [L.mapArrow.EssSurj] (H : D' ⥤ D ⥤ E) [∀ Y, (H.obj Y).CommShift ℤ]
    [∀ {Y Z : D'} (f : Y ⟶ Z), NatTrans.CommShift (H.map f) ℤ] {X Y : D'} (i : X ≅ Y)
    {K : C ⥤ E} [K.CommShift ℤ] [K.IsTriangulated] (e : L ⋙ H.obj X ≅ K)
    [NatTrans.CommShift e.hom ℤ] : (H.obj Y).IsTriangulated :=
  have : (H.obj X).IsTriangulated := isTriangulated_of_precomp_iso e
  have : NatTrans.CommShift (H.mapIso i).hom ℤ := inferInstanceAs (NatTrans.CommShift (H.map _) ℤ)
  isTriangulated_of_iso (H.mapIso i)

end

variable {C₁ C₂ D₁ D₂ E : Type*} [Category* C₁] [Category* C₂] [Category* D₁] [Category* D₂]
  [Category* E] [HasShift C₁ ℤ] [HasShift C₂ ℤ] [HasShift D₁ ℤ] [HasShift D₂ ℤ] [HasShift E ℤ]
  [Preadditive E] [∀ n : ℤ, (shiftFunctor E n).Additive] [HasZeroObject E] [Pretriangulated E]
  (L₁ : C₁ ⥤ D₁) (L₂ : C₂ ⥤ D₂) (W₁ : MorphismProperty C₁) (W₂ : MorphismProperty C₂)
  [L₁.IsLocalization W₁] [L₂.IsLocalization W₂] [L₁.CommShift ℤ] [L₂.CommShift ℤ]
  (G : C₁ ⥤ C₂ ⥤ E) [G.CommShift₂Int] (G' : D₁ ⥤ D₂ ⥤ E) [Lifting₂ L₁ L₂ W₁ W₂ G G']

/-- **Exactness of a localized bifunctor in the second variable.** If the functors `G.obj X` are
triangle functors, then so are the functors `G'.obj Y` for a bifunctor `G'` that lifts `G` to
localizations, where the localization in the second variable is triangulated. -/
theorem isTriangulated_obj_of_localization [HasZeroObject C₂] [HasZeroObject D₂] [Preadditive C₂]
    [Preadditive D₂] [∀ n : ℤ, (shiftFunctor C₂ n).Additive]
    [∀ n : ℤ, (shiftFunctor D₂ n).Additive] [Pretriangulated C₂] [Pretriangulated D₂]
    [W₂.HasLeftCalculusOfFractions] [L₂.IsTriangulated] [∀ X, (G.obj X).IsTriangulated] (Y : D₁) :
    letI := commShift₂OfLocalization L₁ L₂ W₁ W₂ G G' .int
    (G'.obj Y).IsTriangulated :=
  letI := commShift₂OfLocalization L₁ L₂ W₁ W₂ G G' .int
  have := essSurj L₁ W₁
  have := Localization.essSurj_mapArrow L₂ W₂
  let e : L₂ ⋙ G'.obj (L₁.obj (L₁.objPreimage Y)) ≅ G.obj (L₁.objPreimage Y) :=
    (Lifting₂.iso L₁ L₂ W₁ W₂ G G').app _
  have : NatTrans.CommShift e.hom ℤ := commShift_lifting₂Iso_hom_app L₁ L₂ W₁ W₂ G G' .int _
  isTriangulated_obj_of_iso L₂ G' (L₁.objObjPreimageIso Y) e

/-- **Exactness of a localized bifunctor in the first variable.** If the functors `G.flip.obj X` are
triangle functors, then so are the functors `G'.flip.obj Y` for a bifunctor `G'` that lifts `G` to
localizations, where the localization in the first variable is triangulated. -/
theorem isTriangulated_flip_obj_of_localization [HasZeroObject C₁] [HasZeroObject D₁]
    [Preadditive C₁] [Preadditive D₁] [∀ n : ℤ, (shiftFunctor C₁ n).Additive]
    [∀ n : ℤ, (shiftFunctor D₁ n).Additive] [Pretriangulated C₁] [Pretriangulated D₁]
    [W₁.HasLeftCalculusOfFractions] [L₁.IsTriangulated] [∀ X, (G.flip.obj X).IsTriangulated]
    (Y : D₂) :
    letI := commShift₂OfLocalization L₁ L₂ W₁ W₂ G G' .int
    (G'.flip.obj Y).IsTriangulated :=
  letI := commShift₂OfLocalization L₁ L₂ W₁ W₂ G G' .int
  have := essSurj L₂ W₂
  have := Localization.essSurj_mapArrow L₁ W₁
  let e : L₁ ⋙ G'.flip.obj (L₂.obj (L₂.objPreimage Y)) ≅ G.flip.obj (L₂.objPreimage Y) :=
    (Lifting₂.iso L₂ L₁ W₂ W₁ G.flip G'.flip).app _
  have : NatTrans.CommShift e.hom ℤ :=
    commShift_lifting₂Iso_hom_flip_app L₁ L₂ W₁ W₂ G G' .int _
  isTriangulated_obj_of_iso L₁ G'.flip (L₂.objObjPreimageIso Y) e

end CategoryTheory.Functor
