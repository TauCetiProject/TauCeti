/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Restrict
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Restricting adjunctions along faithful functors and to full subcategories

Let `L' ⊣ R'` be an adjunction, and let `L`, `R` be functors which agree with `L'`, `R'` after
applying functors `iC` and `iD`. Mathlib's `Adjunction.restrictFullyFaithful` gives `L ⊣ R` when
`iC` and `iD` are fully faithful. When they are only faithful, as for the forgetful functors of
categories of objects with extra structure, `L ⊣ R` holds once the adjunction bijection and its
inverse preserve the morphisms which lift (`Adjunction.restrictFaithful`).

For full subcategories given by object properties, `Adjunction.fullSubcategory` is the restricted
adjunction. Its unit, its counit and its bijection are those of the original adjunction.
`Adjunction.fullSubcategoryLeft` restricts only the source of the left adjoint, to a full
subcategory which contains the values of the right adjoint.
-/

public section

namespace CategoryTheory.Adjunction

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

section Faithful

variable {C' : Type u₃} [Category.{v₃} C'] {D' : Type u₄} [Category.{v₄} D']
  {iC : C ⥤ C'} {iD : D ⥤ D'} [iC.Faithful] [iD.Faithful]
  {L' : C' ⥤ D'} {R' : D' ⥤ C'} (adj : L' ⊣ R') {L : C ⥤ D} {R : D ⥤ C}
  (comm1 : iC ⋙ L' ≅ L ⋙ iD) (comm2 : iD ⋙ R' ≅ R ⋙ iC)
  (toFun : ∀ X Y, (L.obj X ⟶ Y) → (X ⟶ R.obj Y)) (invFun : ∀ X Y, (X ⟶ R.obj Y) → (L.obj X ⟶ Y))
  (map_toFun : ∀ X Y (φ : L.obj X ⟶ Y), iC.map (toFun X Y φ) =
    adj.homEquiv _ _ (comm1.hom.app X ≫ iD.map φ) ≫ comm2.hom.app Y)
  (map_invFun : ∀ X Y (ψ : X ⟶ R.obj Y), iD.map (invFun X Y ψ) =
    comm1.inv.app X ≫ (adj.homEquiv _ _).symm (iC.map ψ ≫ comm2.inv.app Y))

/-- Restrict an adjunction `L' ⊣ R'` along faithful functors `iC` and `iD` to functors `L` and `R`
which agree with `L'` and `R'` up to isomorphism, given lifts of the adjunction bijection and of its
inverse. -/
def restrictFaithful : L ⊣ R :=
  Adjunction.mkOfHomEquiv
    { homEquiv X Y :=
        { toFun := toFun X Y
          invFun := invFun X Y
          left_inv φ := iD.map_injective <| by simp [map_toFun, map_invFun]
          right_inv ψ := iC.map_injective <| by simp [map_toFun, map_invFun] }
      homEquiv_naturality_left_symm f g := iD.map_injective <| by
        simpa [map_invFun, homEquiv_counit] using (comm1.inv.naturality_assoc f _).symm
      homEquiv_naturality_right f g := iC.map_injective <| by
        have h := comm2.hom.naturality g
        rw [Functor.comp_map, Functor.comp_map] at h
        simp [map_toFun, homEquiv_unit, h] }

/-- The bijection of the restricted adjunction is the given lift. -/
@[simp]
theorem restrictFaithful_homEquiv_apply {X : C} {Y : D} (φ : L.obj X ⟶ Y) :
    (adj.restrictFaithful comm1 comm2 toFun invFun map_toFun map_invFun).homEquiv X Y φ =
      toFun X Y φ := by
  simp [restrictFaithful]

/-- The inverse bijection of the restricted adjunction is the given lift of the inverse. -/
@[simp]
theorem restrictFaithful_homEquiv_symm_apply {X : C} {Y : D} (ψ : X ⟶ R.obj Y) :
    ((adj.restrictFaithful comm1 comm2 toFun invFun map_toFun map_invFun).homEquiv X Y).symm ψ =
      invFun X Y ψ := by
  simp [restrictFaithful]

/-- The unit of the restricted adjunction is that of the original one, up to the comparison
isomorphisms. -/
@[simp]
theorem map_restrictFaithful_unit_app (X : C) :
    iC.map ((adj.restrictFaithful comm1 comm2 toFun invFun map_toFun map_invFun).unit.app X) =
      adj.unit.app (iC.obj X) ≫ R'.map (comm1.hom.app X) ≫ comm2.hom.app (L.obj X) := by
  rw [← homEquiv_id, restrictFaithful_homEquiv_apply]
  refine (map_toFun _ _ _).trans ?_
  simp [homEquiv_unit]

/-- The counit of the restricted adjunction is that of the original one, up to the comparison
isomorphisms. -/
@[simp]
theorem map_restrictFaithful_counit_app (Y : D) :
    iD.map ((adj.restrictFaithful comm1 comm2 toFun invFun map_toFun map_invFun).counit.app Y) =
      comm1.inv.app (R.obj Y) ≫ L'.map (comm2.inv.app Y) ≫ adj.counit.app (iD.obj Y) := by
  rw [← homEquiv_symm_id, restrictFaithful_homEquiv_symm_apply]
  refine (map_invFun _ _ _).trans ?_
  simp [homEquiv_counit]

end Faithful

section FullSubcategory

variable {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) {P : ObjectProperty C} {Q : ObjectProperty D}
  (hL : ∀ X : P.FullSubcategory, Q ((P.ι ⋙ L).obj X))
  (hR : ∀ Y : Q.FullSubcategory, P ((Q.ι ⋙ R).obj Y))

/-- An adjunction `L ⊣ R` restricts to full subcategories preserved by `L` and `R`. On underlying
morphisms its bijection is that of `adj` (`fullSubcategory_homEquiv_apply_hom`,
`fullSubcategory_homEquiv_symm_apply_hom`). -/
noncomputable def fullSubcategory : Q.lift (P.ι ⋙ L) hL ⊣ P.lift (Q.ι ⋙ R) hR :=
  adj.restrictFullyFaithful P.fullyFaithfulι Q.fullyFaithfulι (Iso.refl _) (Iso.refl _)

/-- The unit of the restricted adjunction is the unit of the original one. -/
@[simp]
theorem fullSubcategory_unit_app_hom (X : P.FullSubcategory) :
    ((adj.fullSubcategory hL hR).unit.app X).hom = adj.unit.app X.obj := by
  rw [← ObjectProperty.ι_map, fullSubcategory, map_restrictFullyFaithful_unit_app]
  simp

/-- The counit of the restricted adjunction is the counit of the original one. -/
@[simp]
theorem fullSubcategory_counit_app_hom (Y : Q.FullSubcategory) :
    ((adj.fullSubcategory hL hR).counit.app Y).hom = adj.counit.app Y.obj := by
  rw [← ObjectProperty.ι_map, fullSubcategory, map_restrictFullyFaithful_counit_app,
    Iso.refl_inv, Iso.refl_inv, NatTrans.id_app, NatTrans.id_app]
  -- The comparison maps are identities of objects `(P.lift _ _).obj Y`, which are `R.obj Y.obj`
  -- only after unfolding `lift`, so the identity laws are chained instead of rewritten.
  exact (Category.id_comp _).trans
    ((congrArg (· ≫ _) (L.map_id _)).trans (Category.id_comp _))

/-- The bijection of the restricted adjunction is that of the original one. -/
@[simp]
theorem fullSubcategory_homEquiv_apply_hom {X : P.FullSubcategory} {Y : Q.FullSubcategory}
    (f : (Q.lift (P.ι ⋙ L) hL).obj X ⟶ Y) :
    ((adj.fullSubcategory hL hR).homEquiv X Y f).hom = adj.homEquiv X.obj Y.obj f.hom := by
  simp [homEquiv_unit]

/-- The inverse bijection of the restricted adjunction is that of the original one. -/
@[simp]
theorem fullSubcategory_homEquiv_symm_apply_hom {X : P.FullSubcategory} {Y : Q.FullSubcategory}
    (g : X ⟶ (P.lift (Q.ι ⋙ R) hR).obj Y) :
    (((adj.fullSubcategory hL hR).homEquiv X Y).symm g).hom =
      (adj.homEquiv X.obj Y.obj).symm g.hom := by
  simp [homEquiv_counit]

end FullSubcategory

section FullSubcategoryLeft

variable {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) {P : ObjectProperty C} (hR : ∀ Y, P (R.obj Y))

/-- An adjunction `L ⊣ R` restricts to a full subcategory of the source of `L` which contains the
values of `R`. On underlying morphisms its bijection is that of `adj`
(`fullSubcategoryLeft_homEquiv_apply_hom`, `fullSubcategoryLeft_homEquiv_symm_apply`). -/
noncomputable def fullSubcategoryLeft : P.ι ⋙ L ⊣ P.lift R hR :=
  adj.restrictFullyFaithful P.fullyFaithfulι (Functor.FullyFaithful.id _)
    (Functor.rightUnitor _).symm (Iso.refl _)

/-- The unit of the restricted adjunction is the unit of the original one. -/
@[simp]
theorem fullSubcategoryLeft_unit_app_hom (X : P.FullSubcategory) :
    ((adj.fullSubcategoryLeft hR).unit.app X).hom = adj.unit.app X.obj := by
  rw [← ObjectProperty.ι_map, fullSubcategoryLeft, map_restrictFullyFaithful_unit_app]
  simp

/-- The counit of the restricted adjunction is the counit of the original one. -/
@[simp]
theorem fullSubcategoryLeft_counit_app (Y : D) :
    (adj.fullSubcategoryLeft hR).counit.app Y = adj.counit.app Y := by
  simpa [fullSubcategoryLeft] using adj.map_restrictFullyFaithful_counit_app
    P.fullyFaithfulι (Functor.FullyFaithful.id _) (L := P.ι ⋙ L) (R := P.lift R hR)
    (Functor.rightUnitor _).symm (Iso.refl _) Y

/-- The bijection of the restricted adjunction is that of the original one. -/
@[simp]
theorem fullSubcategoryLeft_homEquiv_apply_hom {X : P.FullSubcategory} {Y : D}
    (f : (P.ι ⋙ L).obj X ⟶ Y) :
    dsimp% only [Functor.comp_obj, ObjectProperty.ι_obj]
      (((adj.fullSubcategoryLeft hR).homEquiv X Y f).hom = adj.homEquiv X.obj Y f) := by
  simp [homEquiv_unit]

/-- The inverse bijection of the restricted adjunction is that of the original one. -/
@[simp]
theorem fullSubcategoryLeft_homEquiv_symm_apply {X : P.FullSubcategory} {Y : D}
    (g : X ⟶ (P.lift R hR).obj Y) :
    dsimp% only [Functor.comp_obj, ObjectProperty.ι_obj]
      (((adj.fullSubcategoryLeft hR).homEquiv X Y).symm g =
        (adj.homEquiv X.obj Y).symm g.hom) := by
  simp [homEquiv_counit]

end FullSubcategoryLeft

end CategoryTheory.Adjunction
