/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.Localization.CalculusOfFractions.Fractions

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

* `CategoryTheory.MorphismProperty.sigmaMap_mem`: a coproduct of morphisms of `W` belongs to `W`.
* `CategoryTheory.Localization.isIso_map_sigmaMap`: the functor `L` inverts a coproduct of morphisms
  of `W`, also without a calculus of fractions.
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

namespace CategoryTheory.MorphismProperty

/-- A coproduct of morphisms of `W` belongs to `W`, if `W` is stable under these coproducts. -/
theorem sigmaMap_mem {C : Type*} [Category* C] (W : MorphismProperty C) {J : Type*}
    [HasCoproductsOfShape J C] [W.IsStableUnderCoproductsOfShape J] {X Y : J → C}
    {f : ∀ j, X j ⟶ Y j} (hf : ∀ j, W (f j)) : W (Limits.Sigma.map f) :=
  MorphismProperty.colimMap _ fun j ↦ hf j.as

end CategoryTheory.MorphismProperty

namespace CategoryTheory.Localization

variable {C D : Type*} [Category* C] [Category* D] (L : C ⥤ D) (W : MorphismProperty C)
  [L.IsLocalization W] {J : Type*} [HasCoproductsOfShape J C] [W.IsStableUnderCoproductsOfShape J]

/-- A coproduct of morphisms of `W` becomes an isomorphism in the localization. -/
theorem isIso_map_sigmaMap {X Y : J → C} {f : ∀ j, X j ⟶ Y j} (hf : ∀ j, W (f j)) :
    IsIso (L.map (Limits.Sigma.map f)) :=
  Localization.inverts L W _ (W.sigmaMap_mem hf)

variable [W.HasRightCalculusOfFractions]

include W in
/-- Morphisms from the image of a coproduct to the image of an object are equal if they agree on the
summands. -/
private theorem map_sigma_hom_ext {X : J → C} {Y : C} {φ ψ : L.obj (∐ X) ⟶ L.obj Y}
    (h : ∀ j, L.map (Sigma.ι X j) ≫ φ = L.map (Sigma.ι X j) ≫ ψ) : φ = ψ := by
  -- Write `φ` and `ψ` as fractions with the same denominator `s`.
  obtain ⟨z, hφ, hψ⟩ := Localization.exists_leftFraction₂ L.op W.op
    (X := Opposite.op Y) (Y := Opposite.op (∐ X)) φ.op ψ.op
  let s := z.s.unop
  have hs : W s := z.hs
  have hf : L.map s ≫ φ = L.map z.f.unop := Quiver.Hom.op_inj <| by
    simpa [s, hφ] using z.fst.map_comp_map_s L.op (Localization.inverts L.op W.op)
  have hg : L.map s ≫ ψ = L.map z.f'.unop := Quiver.Hom.op_inj <| by
    simpa [s, hψ] using z.snd.map_comp_map_s L.op (Localization.inverts L.op W.op)
  -- Pull the denominator back to the summands.
  choose A r hr a ha using fun j ↦ show ∃ (A : C) (r : A ⟶ X j) (_ : W r) (a : A ⟶ _),
      r ≫ Sigma.ι X j = a ≫ s by
    obtain ⟨⟨r, hr, a⟩, h⟩ :=
      (MorphismProperty.LeftFraction.mk (Sigma.ι X j) s hs).exists_rightFraction
    exact ⟨_, r, hr, a, h⟩
  have key (j : J) : L.map (a j ≫ z.f.unop) = L.map (a j ≫ z.f'.unop) := by
    have e : L.map (a j) ≫ L.map s = L.map (r j) ≫ L.map (Sigma.ι X j) := by
      rw [← L.map_comp, ← L.map_comp, ha]
    calc
      L.map (a j ≫ z.f.unop) = L.map (a j) ≫ L.map s ≫ φ := by rw [hf, L.map_comp]
      _ = L.map (a j) ≫ L.map s ≫ ψ := by rw [reassoc_of% e, h, ← reassoc_of% e]
      _ = L.map (a j ≫ z.f'.unop) := by rw [hg, L.map_comp]
  choose B b hb hab using fun j ↦ (MorphismProperty.map_eq_iff_precomp L W _ _).mp (key j)
  have h₁ : Sigma.desc a ≫ s = Limits.Sigma.map r := Sigma.hom_ext _ _ fun j ↦ by simp [ha]
  have h₂ : Limits.Sigma.map b ≫ Sigma.desc a ≫ z.f.unop =
      Limits.Sigma.map b ≫ Sigma.desc a ≫ z.f'.unop :=
    Sigma.hom_ext _ _ fun j ↦ by simpa using hab j
  have := isIso_map_sigmaMap L W hr
  have := isIso_map_sigmaMap L W hb
  have : IsIso (L.map s) := Localization.inverts L W s hs
  have : IsIso (L.map (Sigma.desc a) ≫ L.map s) := by rwa [← L.map_comp, h₁]
  have : IsIso (L.map (Sigma.desc a)) := IsIso.of_isIso_comp_right _ (L.map s)
  have h₃ := congrArg L.map h₂
  simp only [L.map_comp, cancel_epi] at h₃
  rw [← cancel_epi (L.map s), hf, hg, h₃]

include W in
/-- A family of morphisms from the images of the summands extends to the image of the coproduct. -/
private theorem exists_map_ι_comp_eq {X : J → C} {Y : C} (φ : ∀ j, L.obj (X j) ⟶ L.obj Y) :
    ∃ ψ : L.obj (∐ X) ⟶ L.obj Y, ∀ j, L.map (Sigma.ι X j) ≫ ψ = φ j := by
  choose z hz using fun j ↦ Localization.exists_rightFraction L W (φ j)
  have := isIso_map_sigmaMap L W fun j ↦ (z j).hs
  refine ⟨inv (L.map (Limits.Sigma.map fun j ↦ (z j).s)) ≫ L.map (Sigma.desc fun j ↦ (z j).f),
    fun j ↦ ?_⟩
  have e : L.map (z j).s ≫ L.map (Sigma.ι X j) =
      L.map (Sigma.ι _ j) ≫ L.map (Limits.Sigma.map fun j ↦ (z j).s) := by
    rw [← L.map_comp, ← L.map_comp, Sigma.ι_map]
  rw [← cancel_epi (L.map (z j).s), hz, MorphismProperty.RightFraction.map_s_comp_map,
    reassoc_of% e, IsIso.hom_inv_id_assoc, ← L.map_comp, Sigma.ι_comp_desc]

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
/-- **The localized category has coproducts.** Let `C` have the coproducts with index type `J`.
If `W` has a calculus of right fractions and is closed under these coproducts, then `D` has the
coproducts with index type `J`. -/
theorem hasCoproductsOfShape_of_hasRightCalculusOfFractions : HasCoproductsOfShape J D where
  has_colimit K := by
    have := Localization.essSurj L W
    have := preservesCoproductsOfShape_of_hasRightCalculusOfFractions L W J
    let X : J → C := fun j ↦ L.objPreimage (K.obj ⟨j⟩)
    let e : Discrete.functor X ⋙ L ≅ K := Discrete.natIso fun j ↦ L.objObjPreimageIso (K.obj j)
    exact hasColimit_of_iso e.symm

end CategoryTheory.Localization
