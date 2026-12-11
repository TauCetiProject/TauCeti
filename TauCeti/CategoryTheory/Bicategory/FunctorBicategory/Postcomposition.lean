/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Postcomposition
public import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Precomposition
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Pseudofunctor
public import TauCeti.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
import TauCeti.CategoryTheory.Iso.HEq

/-!
# Postcomposition on bicategories of pseudofunctors

Postcomposition by `H : B ⥤ᵖ C` acts on pseudofunctors, strong transformations and
modifications. The construction `H.postcomposition A` packages these operations as a
pseudofunctor `(A ⥤ᵖ B) ⥤ᵖ (A ⥤ᵖ C)`. Its unit and composition comparisons are the
invertible modifications `H.whiskerRightId` and `H.whiskerRightComp`, with components given
by `H.mapId` and `H.mapComp`.

For a strict `2`-functor `H : StrictPseudofunctor B C`, postcomposition and precomposition
on the identity pseudofunctors agree heterogeneously on the identity strong transformation
and the identity adjoint equivalence, and postcomposing a unitor-flanked isomorphism reduces
to the mapped isomorphism flanked by unitors.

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

section

variable {A : Type u₁} [Bicategory.{w₁, v₁} A]

/-- Postcomposing the identity strong transformation gives the identity, up to the invertible
modification with components `H.mapId`. -/
def whiskerRightId (F : A ⥤ᵖ B) : H.whiskerRight (𝟙 F) ≅ 𝟙 (F.comp H) :=
  StrongTrans.isoMk (fun a ↦ H.mapId (F.obj a)) (fun {a b} f ↦ by
    have hleft : H.map₂ (λ_ (F.map f)).inv = (λ_ (H.map (F.map f))).inv ≫
        (H.mapId (F.obj a)).inv ▷ H.map (F.map f) ≫
          (H.mapComp (𝟙 (F.obj a)) (F.map f)).inv := by
      simpa only [Pseudofunctor.toLax_toPrelaxFunctor, Pseudofunctor.toLax_mapId,
        Pseudofunctor.toLax_mapComp] using H.toLax.map₂_leftUnitor (F.map f)
    rw [whiskerRight_naturality, whiskerRightNaturality_hom]
    -- Expose the underlying `𝟙 (F.obj _)` and `(F.comp H).map` components.
    change H.map (F.map f) ◁ (H.mapId (F.obj b)).hom ≫
        (ρ_ (H.map (F.map f))).hom ≫ (λ_ (H.map (F.map f))).inv =
      ((H.mapComp (F.map f) (𝟙 (F.obj b))).inv ≫
          H.map₂ ((ρ_ (F.map f)).hom ≫ (λ_ (F.map f)).inv) ≫
          (H.mapComp (𝟙 (F.obj a)) (F.map f)).hom) ≫
        (H.mapId (F.obj a)).hom ▷ H.map (F.map f)
    simp only [H.map₂_comp, H.map₂_right_unitor, hleft, Category.assoc, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id, Category.comp_id, ← comp_whiskerRight, id_whiskerRight])

@[simp]
theorem whiskerRightId_hom_as_app (F : A ⥤ᵖ B) (a : A) :
    (H.whiskerRightId F).hom.as.app a = (H.mapId (F.obj a)).hom :=
  (rfl)

@[simp]
theorem whiskerRightId_inv_as_app (F : A ⥤ᵖ B) (a : A) :
    (H.whiskerRightId F).inv.as.app a = (H.mapId (F.obj a)).inv :=
  (rfl)

/-- Postcomposing a composite of strong transformations gives the composite of the
postcompositions, up to the invertible modification with components `H.mapComp`. -/
def whiskerRightComp {F G K : A ⥤ᵖ B} (η : F ⟶ G) (θ : G ⟶ K) :
    H.whiskerRight (η ≫ θ) ≅ H.whiskerRight η ≫ H.whiskerRight θ :=
  StrongTrans.isoMk (fun a ↦ H.mapComp (η.app a) (θ.app a)) (fun {a b} f ↦ by
    rw [whiskerRight_naturality, whiskerRightNaturality_hom]
    -- Expose `(η ≫ θ).app _`, `H.whiskerRight _`, and `F.comp H` components directly.
    change H.map (F.map f) ◁ (H.mapComp (η.app b) (θ.app b)).hom ≫
        (α_ (H.map (F.map f)) (H.map (η.app b)) (H.map (θ.app b))).inv ≫
        (H.whiskerRightNaturality η f).hom ▷ H.map (θ.app b) ≫
        (α_ (H.map (η.app a)) (H.map (G.map f)) (H.map (θ.app b))).hom ≫
        H.map (η.app a) ◁ (H.whiskerRightNaturality θ f).hom ≫
        (α_ (H.map (η.app a)) (H.map (θ.app a)) (H.map (K.map f))).inv =
      ((H.mapComp (F.map f) (η.app b ≫ θ.app b)).inv ≫
          H.map₂ ((α_ (F.map f) (η.app b) (θ.app b)).inv ≫
            (η.naturality f).hom ▷ θ.app b ≫ (α_ (η.app a) (G.map f) (θ.app b)).hom ≫
            η.app a ◁ (θ.naturality f).hom ≫ (α_ (η.app a) (θ.app a) (K.map f)).inv) ≫
          (H.mapComp (η.app a ≫ θ.app a) (K.map f)).hom) ≫
        (H.mapComp (η.app a) (θ.app a)).hom ▷ H.map (K.map f)
    simp only [whiskerRightNaturality_hom, H.map₂_comp, H.map₂_associator, map₂_associator_inv,
      H.map₂_whisker_right, H.map₂_whisker_left, comp_whiskerRight, whiskerLeft_comp,
      Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← comp_whiskerRight (H.mapComp (η.app a) (θ.app a)).inv, Iso.inv_hom_id, id_whiskerRight,
      Category.comp_id])

@[simp]
theorem whiskerRightComp_hom_as_app {F G K : A ⥤ᵖ B} (η : F ⟶ G) (θ : G ⟶ K) (a : A) :
    (H.whiskerRightComp η θ).hom.as.app a = (H.mapComp (η.app a) (θ.app a)).hom :=
  (rfl)

@[simp]
theorem whiskerRightComp_inv_as_app {F G K : A ⥤ᵖ B} (η : F ⟶ G) (θ : G ⟶ K) (a : A) :
    (H.whiskerRightComp η θ).inv.as.app a = (H.mapComp (η.app a) (θ.app a)).inv :=
  (rfl)

end

/-- Postcomposition by a pseudofunctor, including its action on strong transformations and
modifications and its unit and composition coherence. -/
-- Exposed so the dependent formulas for maps and comparison cells are well-typed.
@[expose] def postcomposition (A : Type u₁) [Bicategory.{w₁, v₁} A] :
    (A ⥤ᵖ B) ⥤ᵖ (A ⥤ᵖ C) where
  obj F := F.comp H
  map η := H.whiskerRight η
  map₂ m := H.whiskerRight₂ m
  map₂_id := H.whiskerRight₂_id
  map₂_comp m n := H.whiskerRight₂_comp m n
  mapId F := H.whiskerRightId F
  mapComp η θ := H.whiskerRightComp η θ
  map₂_whisker_left η m n α := by
    ext a
    simp only [whiskerRight₂_as_app, homCategory_comp_as_app, whiskerLeft_as_app,
      whiskerRightComp_hom_as_app, whiskerRightComp_inv_as_app]
    -- Expose `(η ≫ m).app a` as `η.app a ≫ m.app a` before rewriting `H.map₂_whisker_left`.
    change H.map₂ (η.app a ◁ α.as.app a) = _
    rw [H.map₂_whisker_left]
    -- `(H.whiskerRight η).app a` reduces to `H.map (η.app a)` at default transparency.
    rfl
  map₂_whisker_right m η := by
    ext a
    simp only [whiskerRight₂_as_app, homCategory_comp_as_app, whiskerRight_as_app,
      whiskerRightComp_hom_as_app, whiskerRightComp_inv_as_app]
    -- Expose `(f ≫ η).app a` as `f.app a ≫ η.app a` before rewriting `H.map₂_whisker_right`.
    change H.map₂ (m.as.app a ▷ η.app a) = _
    rw [H.map₂_whisker_right]
    -- `(H.whiskerRight η).app a` reduces to `H.map (η.app a)` at default transparency.
    rfl
  map₂_associator η θ ι := by
    ext a
    simp only [whiskerRight₂_as_app, homCategory_comp_as_app, whiskerRight_as_app,
      whiskerLeft_as_app, whiskerRightComp_hom_as_app, whiskerRightComp_inv_as_app,
      associator_hom_as_app]
    -- Expose `((η ≫ θ) ≫ ι).app a` as `(η.app a ≫ θ.app a) ≫ ι.app a` before `H.map₂_associator`.
    change H.map₂ (α_ (η.app a) (θ.app a) (ι.app a)).hom = _
    rw [H.map₂_associator]
    -- `(H.whiskerRight _).app a` reduces to `H.map (_.app a)` at default transparency.
    rfl
  map₂_left_unitor η := by
    ext a
    simp only [whiskerRight₂_as_app, homCategory_comp_as_app, whiskerRight_as_app,
      whiskerRightComp_hom_as_app, whiskerRightId_hom_as_app, leftUnitor_hom_as_app]
    -- Expose `((𝟙 _).app a)` as `𝟙 (_.obj a)` before rewriting `H.map₂_left_unitor`.
    change H.map₂ (λ_ (η.app a)).hom = _
    rw [H.map₂_left_unitor]
    rfl
  map₂_right_unitor η := by
    ext a
    simp only [whiskerRight₂_as_app, homCategory_comp_as_app, whiskerLeft_as_app,
      whiskerRightComp_hom_as_app, whiskerRightId_hom_as_app, rightUnitor_hom_as_app]
    -- Expose `((𝟙 _).app a)` as `𝟙 (_.obj a)` before rewriting `H.map₂_right_unitor`.
    change H.map₂ (ρ_ (η.app a)).hom = _
    rw [H.map₂_right_unitor]
    rfl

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

end CategoryTheory.Pseudofunctor

namespace CategoryTheory.StrictPseudofunctor

open Bicategory Pseudofunctor Pseudofunctor.StrongTrans

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]
  (H : StrictPseudofunctor B C)

/-- Postcomposing a unitor-flanked `2`-isomorphism by a strict `2`-functor produces the mapped
`2`-isomorphism flanked by unitors in the target bicategory. -/
theorem mapComp_inv_comp_map₂Iso_rightUnitor_trans_leftUnitor_symm_heq
    {a b : B} {S T : a ⟶ b} (σ : S ≅ T) :
    HEq ((H.toPseudofunctor.mapComp S (𝟙 b)).symm ≪≫
          H.toPseudofunctor.map₂Iso (ρ_ S ≪≫ σ ≪≫ (λ_ T).symm) ≪≫
          H.toPseudofunctor.mapComp (𝟙 a) T)
      (ρ_ (H.map S) ≪≫ H.toPseudofunctor.map₂Iso σ ≪≫ (λ_ (H.map T)).symm) := by
  refine Iso.hext _ _ (congrArg (H.map S ≫ ·) (H.map_id b))
    (congrArg (· ≫ H.map T) (H.map_id a)) ?_
  have hpost : ∀ {X Y Z W W' : H.obj a ⟶ H.obj b} (hW : W = W') (f : X ⟶ Y) (g : Y ⟶ Z)
      (h : Z ⟶ W), HEq (f ≫ g ≫ h ≫ eqToHom hW) (f ≫ g ≫ h) := by
    rintro X Y Z W _ rfl f g h
    simp
  simp only [Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp]
  -- Re-elaborate `toPseudofunctor.map₂` as `H.map₂` so `StrictPseudofunctor` lemmas match.
  change (H.toPseudofunctor.mapComp S (𝟙 b)).inv ≫
      (H.map₂ (ρ_ S).hom ≫ H.map₂ σ.hom ≫ H.map₂ (λ_ T).inv) ≫
      (H.toPseudofunctor.mapComp (𝟙 a) T).hom ≍
    (ρ_ (H.map S)).hom ≫ H.map₂ σ.hom ≫ (λ_ (H.map T)).inv
  rw [H.map₂_rightUnitor_hom, H.map₂_leftUnitor_inv, H.mapComp_eq_eqToIso, H.mapComp_eq_eqToIso]
  simp only [eqToIso.hom, eqToIso.inv, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  exact (eqToHom_comp_heq _ _).trans
    (hpost _ (ρ_ (H.map S)).hom (H.map₂ σ.hom) (λ_ (H.map T)).inv)

/-- Postcomposing the identity equivalence unit component along `H` gives `(ρ_ (𝟙 (H.obj a))).inv`
heterogeneously. -/
theorem mapId_inv_comp_map₂_rightUnitor_inv_comp_mapComp_hom_heq (a : B) :
    HEq ((H.toPseudofunctor.mapId a).inv ≫ H.map₂ (ρ_ (𝟙 a)).inv ≫
          (H.toPseudofunctor.mapComp (𝟙 a) (𝟙 a)).hom)
      (ρ_ (𝟙 (H.obj a))).inv := by
  rw [H.map₂_rightUnitor_inv (𝟙 a), H.mapId_eq_eqToIso, H.mapComp_eq_eqToIso]
  simp only [eqToIso.hom, eqToIso.inv, Category.assoc, eqToHom_trans]
  exact (eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans
    (congr_arg_heq (fun x : H.obj a ⟶ H.obj a ↦ (ρ_ x).inv) (H.map_id a)))

/-- Postcomposing the identity equivalence counit component along `H` gives `(ρ_ (𝟙 (H.obj a))).hom`
heterogeneously. -/
theorem mapComp_inv_comp_map₂_rightUnitor_hom_comp_mapId_hom_heq (a : B) :
    HEq ((H.toPseudofunctor.mapComp (𝟙 a) (𝟙 a)).inv ≫ H.map₂ (ρ_ (𝟙 a)).hom ≫
          (H.toPseudofunctor.mapId a).hom)
      (ρ_ (𝟙 (H.obj a))).hom := by
  rw [H.map₂_rightUnitor_hom (𝟙 a), H.mapId_eq_eqToIso, H.mapComp_eq_eqToIso]
  simp only [eqToIso.hom, eqToIso.inv, Category.assoc, eqToHom_trans_assoc]
  exact (eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans
    (congr_arg_heq (fun x : H.obj a ⟶ H.obj a ↦ (ρ_ x).hom) (H.map_id a)))

/-- Postcomposing and precomposing the identity strong transformation along a strict `2`-functor
agree heterogeneously. -/
theorem whiskerRight_id_heq_whiskerLeft_id :
    HEq (H.toPseudofunctor.whiskerRight (𝟙 (Pseudofunctor.id B)))
      (H.toPseudofunctor.whiskerLeft (𝟙 (Pseudofunctor.id C))) := by
  have heq : (Pseudofunctor.id B).comp H.toPseudofunctor =
      H.toPseudofunctor.comp (Pseudofunctor.id C) :=
    (Pseudofunctor.id_comp H.toPseudofunctor).trans (Pseudofunctor.comp_id H.toPseudofunctor).symm
  have hhom : ∀ {x y : C} {X₁ X₂ Y₁ Y₂ : x ⟶ y} (_ : X₁ = X₂) (_ : Y₁ = Y₂)
      {e₁ : X₁ ≅ Y₁} {e₂ : X₂ ≅ Y₂}, HEq e₁ e₂ → HEq e₁.hom e₂.hom := by
    intro x y X₁ X₂ Y₁ Y₂ hX hY e₁ e₂ he
    subst hX hY
    cases eq_of_heq he
    rfl
  refine StrongTrans.hext heq heq (fun a ↦ heq_of_eq (H.map_id a)) (fun {a b} f ↦ ?_)
  refine Iso.hext _ _ (congrArg (H.map f ≫ ·) (H.map_id b))
    (congrArg (· ≫ H.map f) (H.map_id a)) ?_
  have h := hhom (congrArg (H.map f ≫ ·) (H.map_id b)) (congrArg (· ≫ H.map f) (H.map_id a))
    (H.mapComp_inv_comp_map₂Iso_rightUnitor_trans_leftUnitor_symm_heq (Iso.refl f))
  rw [whiskerRight_naturality, whiskerRightNaturality_hom, whiskerLeft_naturality,
    StrongTrans.categoryStruct_id_naturality_hom]
  -- Expose composite/identity pseudofunctors as `H.map` and `𝟙` so `h` matches by definition.
  change HEq
      ((H.toPseudofunctor.mapComp f (𝟙 b)).inv ≫ H.map₂ ((ρ_ f).hom ≫ (λ_ f).inv) ≫
        (H.toPseudofunctor.mapComp (𝟙 a) f).hom)
      ((ρ_ (H.map f)).hom ≫ (λ_ (H.map f)).inv)
  simpa only [Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_id,
    Iso.refl_hom, Category.id_comp] using h

/-- Postcomposing and precomposing the identity adjoint equivalence along a strict `2`-functor
agree heterogeneously. -/
theorem postcomposition_mapEquivalence_id_heq :
    HEq ((H.toPseudofunctor.postcomposition B).mapEquivalence
          (Bicategory.Equivalence.id (Pseudofunctor.id B)))
      ((H.toPseudofunctor.precomposition C).mapEquivalence
        (Bicategory.Equivalence.id (Pseudofunctor.id C))) := by
  have heq : (Pseudofunctor.id B).comp H.toPseudofunctor =
      H.toPseudofunctor.comp (Pseudofunctor.id C) :=
    (Pseudofunctor.id_comp H.toPseudofunctor).trans (Pseudofunctor.comp_id H.toPseudofunctor).symm
  have hcomp : ∀ {F₁ F₂ : B ⥤ᵖ C} (_ : F₁ = F₂) {a₁ b₁ : F₁ ⟶ F₁} {a₂ b₂ : F₂ ⟶ F₂},
      HEq a₁ a₂ → HEq b₁ b₂ → HEq (a₁ ≫ b₁) (a₂ ≫ b₂) := by
    rintro F _ rfl a₁ b₁ a₂ b₂ ha hb
    cases eq_of_heq ha
    cases eq_of_heq hb
    rfl
  refine Bicategory.Equivalence.hext heq heq
    H.whiskerRight_id_heq_whiskerLeft_id H.whiskerRight_id_heq_whiskerLeft_id ?_ ?_
  · refine StrongTrans.iso_hext heq heq (congr_arg_heq (fun K : B ⥤ᵖ C ↦ 𝟙 K) heq)
      (hcomp heq H.whiskerRight_id_heq_whiskerLeft_id H.whiskerRight_id_heq_whiskerLeft_id)
      fun a ↦ ?_
    simp only [mapEquivalence_unit, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
      homCategory_comp_as_app]
    simp only [postcomposition_mapId, postcomposition_map₂, postcomposition_mapComp,
      whiskerRightId_inv_as_app, whiskerRight₂_as_app, whiskerRightComp_hom_as_app,
      precomposition_mapId, precomposition_map₂, precomposition_mapComp,
      whiskerLeftId_inv_as_app, whiskerLeft₂_as_app, whiskerLeftComp_hom_as_app]
    -- Identify the identity-pseudofunctor endpoints with `𝟙 (H.obj a)` to cancel `𝟙 _ ≫ _ ≫ 𝟙 _`.
    erw [Category.id_comp, Category.comp_id]
    exact H.mapId_inv_comp_map₂_rightUnitor_inv_comp_mapComp_hom_heq a
  · refine StrongTrans.iso_hext heq heq
      (hcomp heq H.whiskerRight_id_heq_whiskerLeft_id H.whiskerRight_id_heq_whiskerLeft_id)
      (congr_arg_heq (fun K : B ⥤ᵖ C ↦ 𝟙 K) heq) fun a ↦ ?_
    simp only [mapEquivalence_counit, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
      homCategory_comp_as_app]
    simp only [postcomposition_mapId, postcomposition_map₂, postcomposition_mapComp,
      whiskerRightId_hom_as_app, whiskerRight₂_as_app, whiskerRightComp_inv_as_app,
      precomposition_mapId, precomposition_map₂, precomposition_mapComp,
      whiskerLeftId_hom_as_app, whiskerLeft₂_as_app, whiskerLeftComp_inv_as_app]
    -- Identify the identity-pseudofunctor endpoints with `𝟙 (H.obj a)` to cancel `𝟙 _ ≫ _ ≫ 𝟙 _`.
    erw [Category.id_comp, Category.comp_id]
    exact H.mapComp_inv_comp_map₂_rightUnitor_hom_comp_mapId_hom_heq a

end CategoryTheory.StrictPseudofunctor
