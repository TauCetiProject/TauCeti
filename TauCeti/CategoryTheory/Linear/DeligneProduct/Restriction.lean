/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Functor.Currying
public import TauCeti.CategoryTheory.Linear.DeligneProduct.Basic
public import TauCeti.CategoryTheory.Preadditive.Mat.Components

/-!
# Restriction and additive comparison for the Deligne tensor product

This file records the ordinary, nonmonoidal restriction comparisons for the linear tensor product
and its finite additive envelope.  Keeping these declarations below the monoidal layer makes them
available to additive consumers.

## Main declarations

* `TauCeti.LinearTensor.uncurryBifunctorCompLiftIso` identifies the restriction of a linear-tensor
  lift with the original uncurried bifunctor.
* `TauCeti.LinearTensor.uncurryRestrictionIso` uncurries a comparison of restrictions.
* `TauCeti.DeligneProduct.liftComparison` specializes the general comparison between
  `Mat_.lift` and `Functor.liftToBiproducts`.
* `TauCeti.DeligneProduct.liftπ` is the corresponding projection to a finite-family entry.
-/

public section

noncomputable section

open CategoryTheory Limits

universe w v₁ v₂ v₃ u₁ u₂ u₃

namespace TauCeti.LinearTensor

variable {k : Type w} [CommSemiring k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v₃} E] [Preadditive E] [Linear k E]
  (F : C ⥤ D ⥤ E) [F.Additive] [F.Linear k] [∀ X, (F.obj X).Additive]
  [∀ X, (F.obj X).Linear k]

/-- Uncurrying the existing restriction isomorphism identifies the restriction of the
linear-tensor extension with the original ordinary-product functor. -/
@[expose] def uncurryBifunctorCompLiftIso :
    Functor.uncurry.obj (bifunctor k C D) ⋙ lift k F ≅ Functor.uncurry.obj F :=
  (Functor.uncurryObjCompIso (bifunctor k C D) (lift k F)).symm ≪≫
    Functor.uncurry.mapIso (bifunctorCompLiftIso k F)

/-- The linear-tensor restriction comparison is the identity on each pure pair. -/
@[simp]
theorem uncurryBifunctorCompLiftIso_hom_app (P : C × D) :
    (uncurryBifunctorCompLiftIso (k := k) F).hom.app P = 𝟙 _ := by
  simp [uncurryBifunctorCompLiftIso]

/-- The inverse linear-tensor restriction comparison is also the identity on each pure pair. -/
@[simp]
theorem uncurryBifunctorCompLiftIso_inv_app (P : C × D) :
    (uncurryBifunctorCompLiftIso (k := k) F).inv.app P = 𝟙 _ := by
  simp [uncurryBifunctorCompLiftIso]

/-- Uncurrying an isomorphism between restrictions gives an isomorphism between the restrictions
of the uncurried canonical pair functor. -/
def uncurryRestrictionIso {G H : LinearTensor k C D ⥤ E}
    (α : bifunctor k C D ⋙ (Functor.whiskeringRight D _ E).obj G ≅
      bifunctor k C D ⋙ (Functor.whiskeringRight D _ E).obj H) :
    Functor.uncurry.obj (bifunctor k C D) ⋙ G ≅
      Functor.uncurry.obj (bifunctor k C D) ⋙ H :=
  (Functor.uncurryObjCompIso (bifunctor k C D) G).symm ≪≫
    Functor.uncurry.mapIso α ≪≫ Functor.uncurryObjCompIso (bifunctor k C D) H

omit [Preadditive E] [Linear k E] in
/-- The uncurried restriction comparison has the components of the given comparison. -/
@[simp]
theorem uncurryRestrictionIso_hom_app {G H : LinearTensor k C D ⥤ E}
    (α : bifunctor k C D ⋙ (Functor.whiskeringRight D _ E).obj G ≅
      bifunctor k C D ⋙ (Functor.whiskeringRight D _ E).obj H) (P : C × D) :
    (uncurryRestrictionIso α).hom.app P = (α.hom.app P.1).app P.2 := by
  simpa [uncurryRestrictionIso] using Category.comp_id ((α.hom.app P.1).app P.2)

omit [Preadditive E] [Linear k E] in
/-- The inverse uncurried restriction comparison has the inverse components of the given
comparison. -/
@[simp]
theorem uncurryRestrictionIso_inv_app {G H : LinearTensor k C D ⥤ E}
    (α : bifunctor k C D ⋙ (Functor.whiskeringRight D _ E).obj G ≅
      bifunctor k C D ⋙ (Functor.whiskeringRight D _ E).obj H) (P : C × D) :
    (uncurryRestrictionIso α).inv.app P = (α.inv.app P.1).app P.2 := by
  simpa [uncurryRestrictionIso] using Category.comp_id ((α.inv.app P.1).app P.2)

/-- The restriction isomorphism used by the linear-tensor uniqueness comparison, uncurried to the
ordinary product. -/
abbrev liftUniqueRestrictionIso (L : LinearTensor k C D ⥤ E)
    (α : bifunctor k C D ⋙ (Functor.whiskeringRight D _ E).obj L ≅ F) :
    Functor.uncurry.obj (bifunctor k C D) ⋙ L ≅
      Functor.uncurry.obj (bifunctor k C D) ⋙ lift k F :=
  uncurryRestrictionIso (α ≪≫ (bifunctorCompLiftIso k F).symm)

end TauCeti.LinearTensor

namespace TauCeti.DeligneProduct

variable {k : Type w} [CommSemiring k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]
  {E : Type (max u₁ u₂)} [Category.{max v₁ v₂} E] [Preadditive E] [Linear k E]
  [HasFiniteBiproducts E]
  (F : C ⥤ D ⥤ E) [F.Additive] [F.Linear k] [∀ X, (F.obj X).Additive]
  [∀ X, (F.obj X).Linear k]

/-- The finite Deligne lift is the original matrix lift of the linear-tensor extension. -/
theorem lift_eq_matLift : lift k F = Mat_.lift (LinearTensor.lift k F) := rfl

/-- The Deligne lift comparison is the general additive comparison between the original matrix
lift and the universe-polymorphic biproduct lift. -/
abbrev liftComparison : lift k F ≅ (LinearTensor.lift k F).liftToBiproducts :=
  Mat_.liftComparison (LinearTensor.lift k F)

/-- Projection from the Deligne lift to one finite-family summand. -/
abbrev liftπ (M : DeligneProduct k C D) (i : M.ι) :
    (lift k F).obj M ⟶ (LinearTensor.lift k F).obj (M.X i) :=
  Mat_.liftπ (LinearTensor.lift k F) M i

/-- The Deligne-lift projection is the actual projection from its defining biproduct. Not a
`simp` lemma: `liftπ` is reducible, so `Mat_.liftπ_eq_biproduct_π` already applies. -/
theorem liftπ_eq_biproduct_π (M : DeligneProduct k C D) (i : M.ι) :
    liftπ F M i = biproduct.π _ i :=
  Mat_.liftπ_eq_biproduct_π (LinearTensor.lift k F) M i

/-- Uncurrying the Deligne restriction identifies it with the composite through the additive
comparison, one-term-family restriction, and linear-tensor restriction. -/
@[expose] def uncurryBifunctorCompLiftIso :
    Functor.uncurry.obj (bifunctor k C D) ⋙ lift k F ≅ Functor.uncurry.obj F :=
  Functor.isoWhiskerLeft (Functor.uncurry.obj (bifunctor k C D)) (liftComparison F) ≪≫
    Functor.associator (Functor.uncurry.obj (LinearTensor.bifunctor k C D))
      (Mat_.embedding (LinearTensor k C D))
      (LinearTensor.lift k F).liftToBiproducts ≪≫
    Functor.isoWhiskerLeft (Functor.uncurry.obj (LinearTensor.bifunctor k C D))
      (Functor.embeddingLiftToBiproductsIso (LinearTensor.lift k F)) ≪≫
    LinearTensor.uncurryBifunctorCompLiftIso F

/-- The comparison through the biproduct lift is the uncurrying of the original Deligne
restriction isomorphism. -/
theorem uncurryBifunctorCompLiftIso_eq :
    uncurryBifunctorCompLiftIso (k := k) F =
      (Functor.uncurryObjCompIso (bifunctor k C D) (lift k F)).symm ≪≫
        Functor.uncurry.mapIso (bifunctorCompLiftIso k F) := by
  apply Iso.ext
  ext P
  -- `uncurryBifunctorCompLiftIso` is typed through the definitional identification of
  -- `Functor.uncurry.obj (bifunctor k C D)` with
  -- `Functor.uncurry.obj (LinearTensor.bifunctor k C D) ⋙ Mat_.embedding _`, so `Iso.trans_hom`
  -- cannot split its component by rewriting; `change` displays the four component factors.
  change (liftComparison F).hom.app _ ≫
    ((Functor.associator (Functor.uncurry.obj (LinearTensor.bifunctor k C D))
        (Mat_.embedding (LinearTensor k C D))
        (LinearTensor.lift k F).liftToBiproducts).hom.app P ≫
      ((Functor.isoWhiskerLeft (Functor.uncurry.obj (LinearTensor.bifunctor k C D))
          (Functor.embeddingLiftToBiproductsIso (LinearTensor.lift k F))).hom.app P ≫
        (LinearTensor.uncurryBifunctorCompLiftIso F).hom.app P)) = _
  rw [Functor.associator_hom_app, LinearTensor.uncurryBifunctorCompLiftIso_hom_app]
  simp only [Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app]
  -- The associator and linear-tensor factors are identities whose objects match their neighbours
  -- only up to the same identification, hence `erw` for the unit laws here and below.
  erw [Category.id_comp, Category.comp_id]
  rw [Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom,
    Functor.uncurryObjCompIso_inv_app]
  erw [Category.id_comp, Category.id_comp]
  simp only [Functor.embeddingLiftToBiproductsIso_hom_app,
    Functor.liftToBiproductsObjIso, Iso.refl_hom]
  rw [Functor.uncurry_mapIso_hom_app,
    bifunctorCompLiftIso_hom_app_app (k := k) F P.1 P.2]
  apply biproduct.hom_ext'
  rintro ⟨⟩
  have h : (PUnit.unit : ((Mat_.embedding (LinearTensor k C D)).obj
      (⟨P.1, P.2⟩ : LinearTensor k C D)).ι) = default := Subsingleton.elim _ _
  rw [h]
  let A := fun i : ((Mat_.embedding (LinearTensor k C D)).obj
      (⟨P.1, P.2⟩ : LinearTensor k C D)).ι ↦
    (LinearTensor.lift k F).obj
      (((Mat_.embedding (LinearTensor k C D)).obj
        (⟨P.1, P.2⟩ : LinearTensor k C D)).X i)
  -- The remaining wrappers are the chosen one-term biproduct and its identity comparison.
  change biproduct.ι A default ≫ 𝟙 _ ≫ biproduct.π A default =
    biproduct.ι A default ≫ biproduct.desc fun _ ↦ 𝟙 ((F.obj P.1).obj P.2)
  erw [Category.id_comp, biproduct.ι_π, biproduct.ι_desc]
  simp only [↓reduceDIte, eqToHom_refl]
  -- Both sides are the identity of `F P.1 P.2`, written through the one-term family's entry.
  rfl

/-- The forward Deligne restriction comparison on a pure pair is the one-term biproduct desc
map. -/
@[simp]
theorem uncurryBifunctorCompLiftIso_hom_app (P : C × D) :
    (uncurryBifunctorCompLiftIso (k := k) F).hom.app P =
      biproduct.desc fun _ ↦ 𝟙 ((F.obj P.1).obj P.2) := by
  rw [uncurryBifunctorCompLiftIso_eq, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom,
    Functor.uncurryObjCompIso_inv_app]
  simp only [Category.id_comp]
  exact bifunctorCompLiftIso_hom_app_app F P.1 P.2

/-- The inverse Deligne restriction comparison on a pure pair is the one-term biproduct lift
map. -/
@[simp]
theorem uncurryBifunctorCompLiftIso_inv_app (P : C × D) :
    (uncurryBifunctorCompLiftIso (k := k) F).inv.app P =
      biproduct.lift fun _ ↦ 𝟙 ((F.obj P.1).obj P.2) := by
  rw [uncurryBifunctorCompLiftIso_eq, Iso.trans_inv, NatTrans.comp_app, Iso.symm_inv,
    Functor.uncurryObjCompIso_hom_app]
  simp only [Category.comp_id]
  exact bifunctorCompLiftIso_inv_app_app F P.1 P.2

/-- Uncurrying a restriction isomorphism between finite-family functors after restricting them to
one-term families. -/
abbrev uncurryRestrictionIso {G H : DeligneProduct k C D ⥤ E}
    (α : bifunctor k C D ⋙ (Functor.whiskeringRight D _ E).obj G ≅
      bifunctor k C D ⋙ (Functor.whiskeringRight D _ E).obj H) :=
  LinearTensor.uncurryRestrictionIso
    (G := Mat_.embedding (LinearTensor k C D) ⋙ G)
    (H := Mat_.embedding (LinearTensor k C D) ⋙ H) α

/-- The restriction isomorphism used by finite Deligne uniqueness, uncurried to the ordinary
product. -/
abbrev liftUniqueRestrictionIso (L : DeligneProduct k C D ⥤ E)
    (α : bifunctor k C D ⋙ (Functor.whiskeringRight D _ E).obj L ≅ F) :
    Functor.uncurry.obj (bifunctor k C D) ⋙ L ≅
      Functor.uncurry.obj (bifunctor k C D) ⋙ lift k F :=
  uncurryRestrictionIso (α ≪≫ (bifunctorCompLiftIso k F).symm)

end TauCeti.DeligneProduct
