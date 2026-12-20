/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Adjunction.Pseudofunctor
public import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Precomp

/-!
# Precomposition on bicategories of pseudofunctors

Precomposition by `P : B ⥤ᵖ B'` acts on pseudofunctors, strong transformations and
modifications. The construction `P.precomposition C` packages these operations as a
pseudofunctor `(B' ⥤ᵖ C) ⥤ᵖ (B ⥤ᵖ C)`; it is `Pseudofunctor.precomp C P`, with the
pseudofunctor `P` as the first argument, and this file names its action on modifications
(`P.whiskerLeft₂`) and states its simp lemmas in these terms. Its unit and composition
comparisons are the identity-component modifications `P.whiskerLeftId` and `P.whiskerLeftComp`.

In particular, restriction of category-valued families along a functor of parameter
groupoids also restricts their morphisms and all comparison cells. This is needed to
transport coherent families, rather than just their values at objects.

The construction extends `Pseudofunctor.whiskerLeft` using Mathlib's bicategory of
pseudofunctors with strong transformations and modifications.

## References

* Niles Johnson and Donald Yau, *2-Dimensional Categories*, Oxford University Press
  (2021), for the bicategory of pseudofunctors and precomposition.
-/

public section

namespace CategoryTheory.Pseudofunctor

open Bicategory StrongTrans

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {B' : Type u₂} [Bicategory.{w₂, v₂} B']
  {C : Type u₃} [Bicategory.{w₃, v₃} C]
  (P : B ⥤ᵖ B')

/-- Restrict a modification along a pseudofunctor. -/
def whiskerLeft₂ {F G : B' ⥤ᵖ C} {η θ : F ⟶ G} (m : η ⟶ θ) :
    P.whiskerLeft η ⟶ P.whiskerLeft θ where
  as.app a := m.as.app (P.obj a)
  as.naturality f := m.as.naturality (P.map f)

@[simp]
lemma whiskerLeft₂_as_app {F G : B' ⥤ᵖ C} {η θ : F ⟶ G} (m : η ⟶ θ) (a : B) :
    (P.whiskerLeft₂ m).as.app a = m.as.app (P.obj a) :=
  (rfl)

@[simp]
lemma whiskerLeft₂_id {F G : B' ⥤ᵖ C} (η : F ⟶ G) :
    P.whiskerLeft₂ (𝟙 η) = 𝟙 (P.whiskerLeft η) := by
  ext a
  rfl

@[simp]
lemma whiskerLeft₂_comp {F G : B' ⥤ᵖ C} {η θ ι : F ⟶ G} (m : η ⟶ θ) (n : θ ⟶ ι) :
    P.whiskerLeft₂ (m ≫ n) = P.whiskerLeft₂ m ≫ P.whiskerLeft₂ n := by
  ext a
  rfl

/-- Precomposition by a pseudofunctor, including its action on strong transformations
and modifications and its unit and composition coherence. It is the pseudofunctor
`Pseudofunctor.precomp C P` of `TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Precomp`. -/
-- Exposed so the dependent formulas for maps and comparison cells are well-typed.
@[expose] def precomposition (C : Type u₃) [Bicategory.{w₃, v₃} C] :
    (B' ⥤ᵖ C) ⥤ᵖ (B ⥤ᵖ C) :=
  precomp C P

-- The next five lemmas unfold `precomposition` to the fields of `precomp C P`; its `map₂` is
-- `P.whiskerLeft₂` written out as a structure.
@[simp]
lemma precomposition_obj (F : B' ⥤ᵖ C) :
    (P.precomposition C).obj F = P.comp F :=
  (rfl)

@[simp]
lemma precomposition_map {F G : B' ⥤ᵖ C} (η : F ⟶ G) :
    (P.precomposition C).map η = P.whiskerLeft η :=
  (rfl)

@[simp]
lemma precomposition_map₂ {F G : B' ⥤ᵖ C} {η θ : F ⟶ G} (m : η ⟶ θ) :
    (P.precomposition C).map₂ m = P.whiskerLeft₂ m :=
  (rfl)

@[simp]
lemma precomposition_mapId (F : B' ⥤ᵖ C) :
    (P.precomposition C).mapId F = P.whiskerLeftId F :=
  (rfl)

@[simp]
lemma precomposition_mapComp {F G H : B' ⥤ᵖ C} (η : F ⟶ G) (θ : G ⟶ H) :
    (P.precomposition C).mapComp η θ = P.whiskerLeftComp η θ :=
  (rfl)

/-- Restricting an adjoint equivalence evaluates its unit at the image object. -/
theorem precomposition_mapEquivalence_unit_hom_as_app {F G : B' ⥤ᵖ C}
    (e : F ≌ G) (a : B) :
    ((P.precomposition C).mapEquivalence e).unit.hom.as.app a =
      e.unit.hom.as.app (P.obj a) := by
  simp only [mapEquivalence_unit, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
    homCategory_comp_as_app]
  simp only [precomposition_mapId, precomposition_map₂,
    precomposition_mapComp, whiskerLeftId_inv_as_app, whiskerLeft₂_as_app,
    whiskerLeftComp_hom_as_app]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- Restricting an adjoint equivalence evaluates its counit at the image object. -/
theorem precomposition_mapEquivalence_counit_hom_as_app {F G : B' ⥤ᵖ C}
    (e : F ≌ G) (a : B) :
    ((P.precomposition C).mapEquivalence e).counit.hom.as.app a =
      e.counit.hom.as.app (P.obj a) := by
  simp only [mapEquivalence_counit, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
    homCategory_comp_as_app]
  simp only [precomposition_mapId, precomposition_map₂,
    precomposition_mapComp, whiskerLeftId_hom_as_app, whiskerLeft₂_as_app,
    whiskerLeftComp_inv_as_app]
  exact (Category.id_comp _).trans (Category.comp_id _)

end CategoryTheory.Pseudofunctor
