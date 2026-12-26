/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.DerivabilityStructureFibrant
public import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma
public import TauCeti.AlgebraicTopology.ModelCategory.Homotopy.Basic

/-!
# Localization and saturation of weak equivalences

A model category's weak equivalences are saturated in its localized category: a morphism is a
weak equivalence exactly when every localization at the weak equivalences sends it to an
isomorphism. So weak equivalences can be tested in any model of the homotopy category. In
particular, a morphism between cofibrant objects is a weak equivalence exactly when precomposition
with it is bijective on right homotopy classes of maps into every fibrant object.

## Main results

* `weakEquivalence_iff_isIso_map`: detection of weak equivalences by a localization.
* `weakEquivalence_of_leftHomotopyRel_id`: a morphism with an inverse up to left homotopy is a weak
  equivalence.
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
  apply weakEquivalence_of_leftHomotopyRel_id_of_bifibrant f g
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
    -- `L` inverts the weak equivalences that compare `f` with `f₀` and `f₀` with `f₁`.
    have hL {A B : C} (w : A ⟶ B) [WeakEquivalence w] : IsIso (L.map w) :=
      Localization.inverts L (weakEquivalences C) w (mem_weakEquivalences w)
    have : IsIso (L.map f₀) := by
      have := hL (CofibrantObject.HoCat.pResolutionObj X)
      have := hL (CofibrantObject.HoCat.pResolutionObj Y)
      have : IsIso (L.map f₀ ≫ L.map (CofibrantObject.HoCat.pResolutionObj Y)) := by
        rw [← L.map_comp, CofibrantObject.HoCat.resolutionMap_fac f, L.map_comp]
        infer_instance
      exact IsIso.of_isIso_comp_right _ (L.map (CofibrantObject.HoCat.pResolutionObj Y))
    have : IsIso (L.map f₁) := by
      have := hL (FibrantObject.HoCat.iResolutionObj (CofibrantObject.HoCat.resolutionObj X))
      have := hL (FibrantObject.HoCat.iResolutionObj (CofibrantObject.HoCat.resolutionObj Y))
      have : IsIso (L.map (FibrantObject.HoCat.iResolutionObj
          (CofibrantObject.HoCat.resolutionObj X)) ≫ L.map f₁) := by
        rw [← L.map_comp, FibrantObject.HoCat.resolutionMap_fac f₀, L.map_comp]
        infer_instance
      exact IsIso.of_isIso_comp_left (L.map (FibrantObject.HoCat.iResolutionObj
        (CofibrantObject.HoCat.resolutionObj X))) _
    have hf₁ : WeakEquivalence f₁ := weakEquivalence_of_isIso_map_of_bifibrant L f₁
    exact (CofibrantObject.HoCat.weakEquivalence_resolutionMap_iff f).1
      ((FibrantObject.HoCat.weakEquivalence_resolutionMap_iff f₀).1 hf₁)

/-- A morphism with a two-sided inverse up to left homotopy is a weak equivalence. No cofibrancy or
fibrancy hypothesis is required. -/
lemma weakEquivalence_of_leftHomotopyRel_id {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X)
    (hgf : LeftHomotopyRel (f ≫ g) (𝟙 X)) (hfg : LeftHomotopyRel (g ≫ f) (𝟙 Y)) :
    WeakEquivalence f := by
  let L := (weakEquivalences C).Q
  refine (weakEquivalence_iff_isIso_map L f).2 ⟨L.map g, ?_, ?_⟩
  · rw [← L.map_comp, ← L.map_id]
    exact (LeftHomotopyRel.factorsThroughLocalization C hgf).map_eq L
  · rw [← L.map_comp, ← L.map_id]
    exact (LeftHomotopyRel.factorsThroughLocalization C hfg).map_eq L

/-- Precomposition by a morphism between cofibrant objects is bijective on localization homs
into a fibrant object exactly when it is bijective on right-homotopy classes. -/
lemma bijective_localization_precomp_iff_rightHomotopyClass_precomp
    {H : Type u''} [Category.{v''} H] (L : C ⥤ H) [L.IsLocalization (weakEquivalences C)]
    {X Y Z : C} [IsCofibrant X] [IsCofibrant Y] [IsFibrant Z] (f : X ⟶ Y) :
    Function.Bijective (fun (x : L.obj Y ⟶ L.obj Z) => L.map f ≫ x) ↔
      Function.Bijective (fun (g : RightHomotopyClass Y Z) => g.precomp f) := by
  have hfun :
      (fun (x : L.obj Y ⟶ L.obj Z) => L.map f ≫ x) ∘
        (rightHomotopyClassToHom L : RightHomotopyClass Y Z → _) =
      (rightHomotopyClassToHom L : RightHomotopyClass X Z → _) ∘
        (fun (g : RightHomotopyClass Y Z) => g.precomp f) := by
    funext g
    obtain ⟨g, rfl⟩ := RightHomotopyClass.mk_surjective g
    simp [Function.comp_apply]
  rw [← Function.Bijective.of_comp_iff _ (bijective_rightHomotopyClassToHom L Y Z), hfun,
    Function.Bijective.of_comp_iff' (bijective_rightHomotopyClassToHom L X Z)]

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
    -- It is enough to test against the images of fibrant objects.
    have : IsIso (coyoneda.map (L.map f).op) :=
      ((FibrantObject.localizerMorphism C).isIso_iff_of_hasRightResolutions L _).2 fun Z ↦
        (isIso_iff_bijective _).2
          ((bijective_localization_precomp_iff_rightHomotopyClass_precomp L f).2
            (hf ((FibrantObject.localizerMorphism C).functor.obj Z) inferInstance))
    have : IsIso (L.map f).op := Coyoneda.isIso _
    exact isIso_of_op _

end HomotopicalAlgebra
