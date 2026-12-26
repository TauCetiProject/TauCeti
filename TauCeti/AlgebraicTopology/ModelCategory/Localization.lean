/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma
public import TauCeti.AlgebraicTopology.ModelCategory.Homotopy

/-!
# Localization and saturation of weak equivalences

A model category's weak equivalences are saturated in its localized category: a morphism is a
weak equivalence exactly when every localization at the weak equivalences sends it to an
isomorphism. So weak equivalences can be tested in any model of the homotopy category. In
particular, a morphism between cofibrant objects is a weak equivalence exactly when precomposition
with it is bijective on right homotopy classes of maps into every fibrant object.

## Main results

* `weakEquivalence_iff_isIso_map`: detection of weak equivalences by a localization.
* `weakEquivalence_iff_bijective_rightHomotopyClass_precomp`: detection of weak equivalences
  between cofibrant objects by homotopy classes.

## References

* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Corollary 2.2.19.
* M. Hovey, *Model categories*, Theorem 1.2.10 (iv).
-/

public section

open CategoryTheory

universe v v'' u u''

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] [ModelCategory C]

/-- A localization at weak equivalences detects weak equivalences between bifibrant objects. -/
private lemma weakEquivalence_of_isIso_map_of_bifibrant {H : Type u''} [Category.{v''} H]
    (L : C ⥤ H) [L.IsLocalization (weakEquivalences C)] {X Y : C}
    [IsCofibrant X] [IsCofibrant Y] [IsFibrant X] [IsFibrant Y]
    (f : X ⟶ Y) [IsIso (L.map f)] : WeakEquivalence f := by
  obtain ⟨g, hg⟩ := map_surjective_of_isLocalization L Y X (inv (L.map f))
  apply weakEquivalence_of_leftHomotopyRel_id f g
  · apply (LeftHomotopyRel.iff_map_eq L X X).2
    simp [hg]
  · apply (LeftHomotopyRel.iff_map_eq L Y Y).2
    simp [hg]

/-- For a model category `C`, a category `H`, and a functor `L : C ⥤ H` localizing the weak
equivalences of `C`, an arbitrary morphism `f` is a weak equivalence if and only if `L.map f` is
an isomorphism. No cofibrancy or fibrancy hypothesis on the source or target of `f` is required. -/
theorem weakEquivalence_iff_isIso_map {H : Type u''} [Category.{v''} H]
    (L : C ⥤ H) [L.IsLocalization (weakEquivalences C)]
    {X Y : C} (f : X ⟶ Y) :
    WeakEquivalence f ↔ IsIso (L.map f) := by
  constructor
  · intro hf
    exact Localization.inverts L (weakEquivalences C) f (by rwa [← weakEquivalence_iff])
  · intro hf
    let _ : IsIso (L.map f) := hf
    let f₀ := CofibrantObject.HoCat.resolutionMap f
    let f₁ := FibrantObject.HoCat.resolutionMap f₀
    -- Both resolutions are natural isomorphisms after localization.
    let _ : IsIso (L.map f₀) := (NatIso.isIso_map_iff
      (asIso (CofibrantObject.HoCat.resolutionCompToLocalizationNatTrans L)) f).2 hf
    let _ : IsIso (L.map f₁) := (NatIso.isIso_map_iff
      (asIso (FibrantObject.HoCat.resolutionCompToLocalizationNatTrans L)) f₀).1 inferInstance
    have hf₁ : WeakEquivalence f₁ := weakEquivalence_of_isIso_map_of_bifibrant L f₁
    exact (CofibrantObject.HoCat.weakEquivalence_resolutionMap_iff f).1
      ((FibrantObject.HoCat.weakEquivalence_resolutionMap_iff f₀).1 hf₁)

/-- Precomposition by a morphism between cofibrant objects is bijective on localization homs
into a fibrant object exactly when it is bijective on right-homotopy classes. -/
lemma bijective_localization_precomp_iff_rightHomotopyClass_precomp
    {H : Type u''} [Category.{v''} H] (L : C ⥤ H) [L.IsLocalization (weakEquivalences C)]
    {X Y Z : C} [IsCofibrant X] [IsCofibrant Y] [IsFibrant Z] (f : X ⟶ Y) :
    Function.Bijective (fun (x : L.obj Y ⟶ L.obj Z) => L.map f ≫ x) ↔
      Function.Bijective (fun (g : RightHomotopyClass Y Z) => g.precomp f) := by
  calc
    Function.Bijective (fun (x : L.obj Y ⟶ L.obj Z) => L.map f ≫ x) ↔
        Function.Bijective ((fun (x : L.obj Y ⟶ L.obj Z) => L.map f ≫ x) ∘
          (rightHomotopyClassToHom L : RightHomotopyClass Y Z → _)) :=
      (Function.Bijective.of_comp_iff _ (bijective_rightHomotopyClassToHom L Y Z)).symm
    _ ↔ Function.Bijective ((rightHomotopyClassToHom L : RightHomotopyClass X Z → _) ∘
          (fun (g : RightHomotopyClass Y Z) => g.precomp f)) := by
      have hfun :
          (fun (x : L.obj Y ⟶ L.obj Z) => L.map f ≫ x) ∘
            (rightHomotopyClassToHom L : RightHomotopyClass Y Z → _) =
          (rightHomotopyClassToHom L : RightHomotopyClass X Z → _) ∘
            (fun (g : RightHomotopyClass Y Z) => g.precomp f) := by
        funext g
        obtain ⟨g, rfl⟩ := RightHomotopyClass.mk_surjective g
        simp [Function.comp_apply]
      rw [hfun]
    _ ↔ Function.Bijective (fun (g : RightHomotopyClass Y Z) => g.precomp f) :=
      Function.Bijective.of_comp_iff' (bijective_rightHomotopyClassToHom L X Z) _

/-- A morphism between cofibrant objects is a weak equivalence exactly when precomposition with it
is bijective on right homotopy classes of maps into every fibrant object. -/
lemma weakEquivalence_iff_bijective_rightHomotopyClass_precomp
    {X Y : C} [IsCofibrant X] [IsCofibrant Y] (f : X ⟶ Y) :
    WeakEquivalence f ↔ ∀ (Z : C), IsFibrant Z →
      Function.Bijective (fun (g : RightHomotopyClass Y Z) => g.precomp f) := by
  constructor
  · intro hf Z hZ
    exact RightHomotopyClass.precomp_bijective_of_weakEquivalence Z f
  · intro hf
    let L := (weakEquivalences C).Q
    apply (weakEquivalence_iff_isIso_map L f).2
    apply isIso_of_coyoneda_map_bijective
    intro T
    -- Every object of the localization is isomorphic to the image of a fibrant object.
    let i := FibrantObject.HoCat.iResolutionObj (L.objPreimage T)
    have : IsIso (L.map i) := (weakEquivalence_iff_isIso_map L i).1 inferInstance
    let e := (asIso (L.map i)).symm ≪≫ L.objObjPreimageIso T
    obtain ⟨hinj, hsurj⟩ :=
      (bijective_localization_precomp_iff_rightHomotopyClass_precomp L f).2
        (hf (FibrantObject.HoCat.resolutionObj (L.objPreimage T)) inferInstance)
    refine ⟨fun x y hxy ↦ ?_, fun x ↦ ?_⟩
    · rw [← cancel_mono e.inv]
      apply hinj
      simpa only [Category.assoc] using congrArg (fun k => k ≫ e.inv) hxy
    · obtain ⟨y, hy⟩ := hsurj (x ≫ e.inv)
      refine ⟨y ≫ e.hom, ?_⟩
      dsimp only at hy ⊢
      rw [← Category.assoc, hy, Category.assoc, e.inv_hom_id, Category.comp_id]

end HomotopicalAlgebra
