/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Mathlib.CategoryTheory.MorphismProperty.Limits

/-!
# Coproducts in a localization with a calculus of right fractions

Let `L : C ⥤ D` be the localization of a category at a class `W` of morphisms that has a calculus
of right fractions. If `C` has the coproducts with index type `J`, and `W` is closed under them,
then `D` has these coproducts and `L` preserves them.

Mathlib has the statement for finite products and for each class `W` that contains the identities.
The proof there compares `D` with a localization of the category of families, and this comparison
needs a finite `J`. With fractions, `J` can have any size: a family of fractions has the coproduct
of the denominators as a common denominator.

An example is the quotient of a triangulated category by a localizing subcategory. Fargues and
Scholze use such quotients of categories `Ind Perf` and `IndCoh`, for example the separated quotient
for a t-structure.

## Main results

* `CategoryTheory.Localization.nonempty_isColimit_map_sigma`: the functor `L` sends a coproduct to a
  coproduct.
* `CategoryTheory.Localization.preservesCoproductsOfShape_of_hasRightCalculusOfFractions`: the
  functor `L` preserves the coproducts with index type `J`.
* `CategoryTheory.Localization.hasCoproductsOfShape_of_hasRightCalculusOfFractions`: the category
  `D` has the coproducts with index type `J`.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition VIII.5.13](https://arxiv.org/abs/2102.13459)
* A. Neeman, *Triangulated categories*, Corollary 3.2.11
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.Localization

variable {C D : Type*} [Category* C] [Category* D] (L : C ⥤ D) (W : MorphismProperty C)
  [L.IsLocalization W] {J : Type*} [HasCoproductsOfShape J C] [W.IsStableUnderCoproductsOfShape J]

/-- A coproduct of morphisms of `W` becomes an isomorphism in the localization. -/
private theorem isIso_map_sigma_map {X Y : J → C} {f : ∀ j, X j ⟶ Y j} (hf : ∀ j, W (f j)) :
    IsIso (L.map (Limits.Sigma.map f)) :=
  Localization.inverts L W _ (MorphismProperty.colimMap _ fun j ↦ hf j.as)

variable [W.HasRightCalculusOfFractions]

include W in
/-- Morphisms from the image of a coproduct to the image of an object are equal if they agree on the
summands. -/
private theorem map_sigma_hom_ext {X : J → C} {Y : C} {φ ψ : L.obj (∐ X) ⟶ L.obj Y}
    (h : ∀ j, L.map (Sigma.ι X j) ≫ φ = L.map (Sigma.ι X j) ≫ ψ) : φ = ψ := by
  -- Write `φ` and `ψ` as fractions with the same denominator `t ≫ s`.
  obtain ⟨⟨s, hs, f⟩, hφ⟩ := Localization.exists_rightFraction L W φ
  obtain ⟨⟨t, ht, g⟩, hψ⟩ := Localization.exists_rightFraction L W (L.map s ≫ ψ)
  have := Localization.inverts L W s hs
  have := Localization.inverts L W t ht
  have hf : L.map (t ≫ s) ≫ φ = L.map (t ≫ f) := by
    rw [L.map_comp, L.map_comp, Category.assoc, hφ]
    exact congrArg (L.map t ≫ ·)
      (MorphismProperty.RightFraction.map_s_comp_map (.mk s hs f) L (Localization.inverts L W))
  have hg : L.map (t ≫ s) ≫ ψ = L.map g := by
    rw [L.map_comp, Category.assoc, hψ]
    exact MorphismProperty.RightFraction.map_s_comp_map (.mk t ht g) L (Localization.inverts L W)
  -- Pull the denominator back to the summands.
  choose A r hr a ha using fun j ↦ show ∃ (A : C) (r : A ⟶ X j) (_ : W r) (a : A ⟶ _),
      r ≫ Sigma.ι X j = a ≫ t ≫ s by
    obtain ⟨⟨r, hr, a⟩, h⟩ := (MorphismProperty.LeftFraction.mk (Sigma.ι X j) (t ≫ s)
      (W.comp_mem _ _ ht hs)).exists_rightFraction
    exact ⟨_, r, hr, a, h⟩
  have key (j : J) : L.map (a j ≫ t ≫ f) = L.map (a j ≫ g) := by
    rw [L.map_comp, ← hf, L.map_comp (a j) g, ← hg, ← Category.assoc, ← Category.assoc,
      ← L.map_comp, ← ha, L.map_comp, Category.assoc, Category.assoc, h]
  choose B b hb hab using fun j ↦ (MorphismProperty.map_eq_iff_precomp L W _ _).mp (key j)
  have h₁ : Sigma.desc a ≫ t ≫ s = Limits.Sigma.map r := Sigma.hom_ext _ _ fun j ↦ by simp [ha]
  have h₂ : Limits.Sigma.map b ≫ Sigma.desc a ≫ t ≫ f = Limits.Sigma.map b ≫ Sigma.desc a ≫ g :=
    Sigma.hom_ext _ _ fun j ↦ by simpa using hab j
  have := isIso_map_sigma_map L W hr
  have := isIso_map_sigma_map L W hb
  have : IsIso (L.map (t ≫ s)) := by rw [L.map_comp]; infer_instance
  have : IsIso (L.map (Sigma.desc a) ≫ L.map (t ≫ s)) := by rwa [← L.map_comp, h₁]
  have : IsIso (L.map (Sigma.desc a)) := IsIso.of_isIso_comp_right _ (L.map (t ≫ s))
  have h₃ := congrArg L.map h₂
  rw [L.map_comp, L.map_comp, L.map_comp (Limits.Sigma.map b), L.map_comp (Sigma.desc a),
    cancel_epi, cancel_epi] at h₃
  rw [← cancel_epi (L.map (t ≫ s)), hf, hg, h₃]

include W in
/-- A family of morphisms from the images of the summands extends to the image of the coproduct. -/
private theorem exists_map_ι_comp_eq {X : J → C} {Y : C} (φ : ∀ j, L.obj (X j) ⟶ L.obj Y) :
    ∃ ψ : L.obj (∐ X) ⟶ L.obj Y, ∀ j, L.map (Sigma.ι X j) ≫ ψ = φ j := by
  choose z hz using fun j ↦ Localization.exists_rightFraction L W (φ j)
  have := isIso_map_sigma_map L W fun j ↦ (z j).hs
  refine ⟨inv (L.map (Limits.Sigma.map fun j ↦ (z j).s)) ≫ L.map (Sigma.desc fun j ↦ (z j).f),
    fun j ↦ ?_⟩
  have := Localization.inverts L W _ (z j).hs
  rw [← cancel_epi (L.map (z j).s), hz, MorphismProperty.RightFraction.map_s_comp_map,
    ← Category.assoc, ← L.map_comp, ← Sigma.ι_map (fun j ↦ (z j).s) j, L.map_comp, Category.assoc,
    IsIso.hom_inv_id_assoc, ← L.map_comp, Sigma.ι_comp_desc]

include W in
/-- **The localization functor sends a coproduct to a coproduct.** -/
theorem nonempty_isColimit_map_sigma (X : J → C) :
    Nonempty (IsColimit (Cofan.mk (L.obj (∐ X)) fun j ↦ L.map (Sigma.ι X j))) := by
  have := Localization.essSurj L W
  have hY (Y : D) (φ : ∀ j, L.obj (X j) ⟶ Y) :
      ∃ ψ : L.obj (∐ X) ⟶ Y, ∀ j, L.map (Sigma.ι X j) ≫ ψ = φ j := by
    obtain ⟨ψ, hψ⟩ := exists_map_ι_comp_eq L W fun j ↦ φ j ≫ (L.objObjPreimageIso Y).inv
    exact ⟨ψ ≫ (L.objObjPreimageIso Y).hom, fun j ↦ by rw [← Category.assoc, hψ]; simp⟩
  choose d hd using hY
  refine ⟨Cofan.IsColimit.mk _ (fun s ↦ d _ s.inj) (fun s j ↦ hd _ _ j) fun s m hm ↦ ?_⟩
  rw [← cancel_mono (L.objObjPreimageIso _).inv]
  refine map_sigma_hom_ext L W fun j ↦ ?_
  rw [← Category.assoc, ← Category.assoc, hd]
  exact congrArg (· ≫ _) (hm j)

variable (J)

include W in
/-- **The localization functor preserves coproducts**, if the class `W` has a calculus of right
fractions and is closed under these coproducts. -/
theorem preservesCoproductsOfShape_of_hasRightCalculusOfFractions :
    PreservesColimitsOfShape (Discrete J) L := by
  have (X : J → C) : PreservesColimit (Discrete.functor X) L :=
    preservesColimit_of_preserves_colimit_cocone (coproductIsCoproduct X)
      ((isColimitMapCoconeCofanMkEquiv L X _).symm (nonempty_isColimit_map_sigma L W X).some)
  exact preservesColimitsOfShape_of_discrete L

include L W in
/-- **The localized category has coproducts**, if the class `W` has a calculus of right fractions
and is closed under these coproducts. -/
theorem hasCoproductsOfShape_of_hasRightCalculusOfFractions : HasCoproductsOfShape J D where
  has_colimit K := by
    have := Localization.essSurj L W
    have := preservesCoproductsOfShape_of_hasRightCalculusOfFractions L W J
    let X : J → C := fun j ↦ L.objPreimage (K.obj ⟨j⟩)
    let e : Discrete.functor X ⋙ L ≅ K := Discrete.natIso fun j ↦ L.objObjPreimageIso (K.obj j)
    have : HasColimit (Discrete.functor X ⋙ L) :=
      ⟨_, isColimitOfPreserves L (colimit.isColimit (Discrete.functor X))⟩
    exact hasColimit_of_iso e.symm

end CategoryTheory.Localization
