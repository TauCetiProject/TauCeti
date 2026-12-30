/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.FreeYoneda

/-!
# Morphisms out of sheafified representables

On a site, morphisms from the sheafification of the presheaf represented by `U` to a sheaf of sets
`F` are the sections of `F` over `U`. This is the case of the identity adjunction of
`CategoryTheory.Adjunction.uliftFreeYonedaSectionsEquiv`, stated without the whiskering by the
identity functor.

## Main results

* `CategoryTheory.GrothendieckTopology.sheafifyULiftYonedaEquiv`: this bijection.
* `existsUnique_sheafifyULiftYoneda`: for a family generating a covering sieve, compatible
  maps from its sheafified representables into any sheaf of sets glue uniquely.
-/

public section

open CategoryTheory Opposite

universe t v u

namespace CategoryTheory.GrothendieckTopology

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J (Type (max t v))]

/-- Morphisms from the sheafification of the presheaf represented by `U` to a sheaf `F` are the
sections of `F` over `U`. -/
noncomputable def sheafifyULiftYonedaEquiv {U : C} {F : Sheaf J (Type (max t v))} :
    ((presheafToSheaf J (Type (max t v))).obj (uliftYoneda.{t}.obj U) ⟶ F) ≃ F.obj.obj (op U) :=
  Adjunction.id.uliftFreeYonedaSectionsEquiv J U F

/-- The section corresponding to `α` is the value of `α` at the image of the identity of `U` under
the sheafification map. -/
theorem sheafifyULiftYonedaEquiv_apply {U : C} {F : Sheaf J (Type (max t v))}
    (α : (presheafToSheaf J (Type (max t v))).obj (uliftYoneda.{t}.obj U) ⟶ F) :
    sheafifyULiftYonedaEquiv α =
      α.hom.app (op U)
        ((CategoryTheory.toSheafify J (uliftYoneda.{t}.obj U)).app (op U) ⟨𝟙 U⟩) := by
  rw [sheafifyULiftYonedaEquiv, Adjunction.uliftFreeYonedaSectionsEquiv_apply,
    uliftYonedaEquiv_apply, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
    sheafificationAdjunction_unit_app]
  -- What remains is the unit of the whiskered identity adjunction, which is the identity.
  rfl

/-- `sheafifyULiftYonedaEquiv` is natural in the sheaf. -/
@[simp]
theorem sheafifyULiftYonedaEquiv_comp {U : C} {F G : Sheaf J (Type (max t v))}
    (α : (presheafToSheaf J (Type (max t v))).obj (uliftYoneda.{t}.obj U) ⟶ F) (β : F ⟶ G) :
    sheafifyULiftYonedaEquiv (α ≫ β) = β.hom.app (op U) (sheafifyULiftYonedaEquiv α) :=
  Adjunction.id.uliftFreeYonedaSectionsEquiv_naturality_right J α β

/-- `sheafifyULiftYonedaEquiv` is natural in the object of the site. -/
-- The high priority makes this fire before `sheafifyULiftYonedaEquiv_comp`.
@[simp high]
theorem sheafifyULiftYonedaEquiv_naturality {U V : C} {F : Sheaf J (Type (max t v))} (k : V ⟶ U)
    (α : (presheafToSheaf J (Type (max t v))).obj (uliftYoneda.{t}.obj U) ⟶ F) :
    sheafifyULiftYonedaEquiv
        ((presheafToSheaf J (Type (max t v))).map (uliftYoneda.{t}.map k) ≫ α) =
      F.obj.map k.op (sheafifyULiftYonedaEquiv α) :=
  Adjunction.id.uliftFreeYonedaSectionsEquiv_naturality_left J k F α

/-- The section corresponding to the sheafification of the map represented by `k` is the image of
`k` under the sheafification map. -/
@[simp]
theorem sheafifyULiftYonedaEquiv_map_uliftYoneda_map {U V : C} (k : V ⟶ U) :
    sheafifyULiftYonedaEquiv
        ((presheafToSheaf J (Type (max t v))).map (uliftYoneda.{t}.map k)) =
      (CategoryTheory.toSheafify J (uliftYoneda.{t}.obj U)).app (op V) ⟨k⟩ := by
  rw [← Category.comp_id ((presheafToSheaf J (Type (max t v))).map (uliftYoneda.{t}.map k)),
    sheafifyULiftYonedaEquiv_naturality, sheafifyULiftYonedaEquiv_apply]
  refine (NatTrans.naturality_apply
    (CategoryTheory.toSheafify J (uliftYoneda.{t}.obj U)) k.op ⟨𝟙 U⟩).symm.trans ?_
  -- Restricting the identity of `U` along `k` gives `k ≫ 𝟙 U`.
  change (CategoryTheory.toSheafify J (uliftYoneda.{t}.obj U)).app (op V) ⟨k ≫ 𝟙 U⟩ = _
  rw [Category.comp_id]

/-- The inverse of `sheafifyULiftYonedaEquiv` is natural in the sheaf. -/
@[simp, reassoc]
theorem sheafifyULiftYonedaEquiv_symm_comp {U : C} {F G : Sheaf J (Type (max t v))}
    (x : F.obj.obj (op U)) (β : F ⟶ G) :
    sheafifyULiftYonedaEquiv.symm x ≫ β = sheafifyULiftYonedaEquiv.symm (β.hom.app (op U) x) :=
  sheafifyULiftYonedaEquiv.injective (by simp)

/-- The inverse of `sheafifyULiftYonedaEquiv` is natural in the object of the site. -/
@[simp, reassoc]
theorem sheafifyULiftYonedaEquiv_symm_map {U V : C} {F : Sheaf J (Type (max t v))} (k : V ⟶ U)
    (x : F.obj.obj (op U)) :
    sheafifyULiftYonedaEquiv.symm (F.obj.map k.op x) =
      (presheafToSheaf J (Type (max t v))).map (uliftYoneda.{t}.map k) ≫
        sheafifyULiftYonedaEquiv.symm x :=
  sheafifyULiftYonedaEquiv.injective
    (by simp only [sheafifyULiftYonedaEquiv_naturality, Equiv.apply_symm_apply])

/-- The morphism corresponding to the section `x` sends the image of `f` under the sheafification
map to the restriction of `x` along `f`. -/
@[simp]
theorem sheafifyULiftYonedaEquiv_symm_app_apply {U V : C} {F : Sheaf J (Type (max t v))}
    (x : F.obj.obj (op U)) (f : V ⟶ U) :
    (sheafifyULiftYonedaEquiv.symm x).hom.app (op V)
        ((CategoryTheory.toSheafify J (uliftYoneda.{t}.obj U)).app (op V) ⟨f⟩) =
      F.obj.map f.op x := by
  rw [← sheafifyULiftYonedaEquiv_map_uliftYoneda_map, ← sheafifyULiftYonedaEquiv_comp,
    ← sheafifyULiftYonedaEquiv_symm_map, Equiv.apply_symm_apply]

/-- For any family generating a covering sieve, maps from its sheafified representables
to a sheaf of sets glue uniquely if they agree on all common refinements in the site. -/
theorem existsUnique_sheafifyULiftYoneda {ι : Type*} {X : C} {Y : ι → C}
    {π : ∀ i, Y i ⟶ X} (hπ : Sieve.generate (Presieve.ofArrows Y π) ∈ J X)
    {G : Sheaf J (Type (max t v))}
    (f : ∀ i, (presheafToSheaf J _).obj (uliftYoneda.{t}.obj (Y i)) ⟶ G)
    (hf : ∀ i j (Z : C) (a : Z ⟶ Y i) (b : Z ⟶ Y j), a ≫ π i = b ≫ π j →
      (presheafToSheaf J _).map (uliftYoneda.{t}.map a) ≫ f i =
        (presheafToSheaf J _).map (uliftYoneda.{t}.map b) ≫ f j) :
    ∃! m : (presheafToSheaf J _).obj (uliftYoneda.{t}.obj X) ⟶ G,
      ∀ i, (presheafToSheaf J _).map (uliftYoneda.{t}.map (π i)) ≫ m = f i := by
  have hs := ((isSheaf_iff_isSheaf_of_type _ _).mp G.property).isSheafFor _ hπ
  have h := Presieve.isSheafFor_of_nat_equiv
    (P₂ := (uliftYoneda.{t} ⋙ presheafToSheaf J _).op ⋙ CategoryTheory.yoneda.obj G)
    (fun _ ↦ sheafifyULiftYonedaEquiv.{t}.symm)
    (fun _ _ k x ↦ sheafifyULiftYonedaEquiv_symm_map.{t} k x) hs
  exact (Presieve.isSheafFor_arrows_iff _ _).mp h f hf

end CategoryTheory.GrothendieckTopology
