/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Derived.Exchange
import TauCeti.CategoryTheory.Adjunction.Mates

/-!
# Identity squares for derived étale exchange

The two pasting laws for derived exchange have different units. Base change along an
identity acts trivially on total direct image, and exchanging the direct image of an
identity acts trivially on inverse image. We give the actual transformations, including
the comparisons with identity functors, so that neither formula requires strict units.

As for composition, Mathlib's `conjugateIsoEquiv` transports the inverse-image comparison
to the right adjoint. The formulas for the unit and counit identify the resulting
adjunction with the identity adjunction.
-/

public noncomputable section

open CategoryTheory DerivedCategory Functor

universe u w₁ w₂ w₃ w₄

namespace AlgebraicGeometry.Scheme

variable {Λ : Type u} [Ring Λ] (X : Scheme.{u})
  [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]

/-- Total direct image along the identity, compared with the identity functor by
conjugating the inverse-image comparison. -/
def smallEtaleTotalDirectImageId :
    (𝟙 X : X ⟶ X).smallEtaleTotalDirectImage Λ ≅ 𝟭 _ :=
  conjugateIsoEquiv ((𝟙 X : X ⟶ X).smallEtaleDerivedAdjunction Λ) Adjunction.id
    (X.smallEtaleDerivedPullbackId (Λ := Λ)).symm

/-- The forward comparison is conjugate to inserting the identity pullback. -/
theorem smallEtaleTotalDirectImageId_hom :
    (X.smallEtaleTotalDirectImageId (Λ := Λ)).hom =
      conjugateEquiv ((𝟙 X : X ⟶ X).smallEtaleDerivedAdjunction Λ) Adjunction.id
        (X.smallEtaleDerivedPullbackId (Λ := Λ)).inv := (rfl)

/-- The inverse comparison is conjugate to removing the identity pullback. -/
theorem smallEtaleTotalDirectImageId_inv :
    (X.smallEtaleTotalDirectImageId (Λ := Λ)).inv =
      conjugateEquiv Adjunction.id ((𝟙 X : X ⟶ X).smallEtaleDerivedAdjunction Λ)
        (X.smallEtaleDerivedPullbackId (Λ := Λ)).hom := (rfl)

variable (K : DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)))

/-- The unit for the identity inserts the two identity comparisons. -/
theorem smallEtaleDerivedAdjunction_id_unit_app :
    ((𝟙 X : X ⟶ X).smallEtaleDerivedAdjunction Λ).unit.app K =
      (X.smallEtaleDerivedPullbackId (Λ := Λ)).inv.app K ≫
        (X.smallEtaleTotalDirectImageId (Λ := Λ)).inv.app
          (((𝟙 X : X ⟶ X).smallEtaleDerivedPullback Λ).obj K) := by
  rw [← cancel_mono ((X.smallEtaleTotalDirectImageId (Λ := Λ)).hom.app _),
    Category.assoc, Iso.inv_hom_id_app, smallEtaleTotalDirectImageId_hom,
    unit_conjugateEquiv]
  simp [Adjunction.id]

/-- The counit for the identity removes the two identity comparisons. -/
theorem smallEtaleDerivedAdjunction_id_counit_app :
    ((𝟙 X : X ⟶ X).smallEtaleDerivedAdjunction Λ).counit.app K =
      (X.smallEtaleDerivedPullbackId (Λ := Λ)).hom.app
        (((𝟙 X : X ⟶ X).smallEtaleTotalDirectImage Λ).obj K) ≫
      (X.smallEtaleTotalDirectImageId (Λ := Λ)).hom.app K := by
  rw [smallEtaleTotalDirectImageId_hom, conjugateEquiv_adjunction_id,
    Iso.hom_inv_id_app_assoc]

namespace Hom

variable {X} {Y X' Y' : Scheme.{u}}
  [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₃} (Sheaf (smallEtaleTopology X') (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₄} (Sheaf (smallEtaleTopology Y') (ModuleCat.{u} Λ))]

/-- The derived square comparison factors through the pullbacks of the two composites. -/
theorem smallEtaleDerivedPullbackSquareIso_hom_eq_comp (f : X ⟶ Y) (g : Y' ⟶ Y)
    (f' : X' ⟶ Y') (g' : X' ⟶ X) (h : f' ≫ g = g' ≫ f) :
    (f.smallEtaleDerivedPullbackSquareIso (Λ := Λ) g f' g' h).hom =
      (f'.smallEtaleDerivedPullbackComp (Λ := Λ) g).inv ≫
        (smallEtalePullbackCongr h (ModuleCat.{u} Λ)).hom.mapDerivedCategory ≫
          (g'.smallEtaleDerivedPullbackComp (Λ := Λ) f).hom := by
  simp only [smallEtaleDerivedPullbackSquareIso_hom, TwoSquare.mapDerivedCategory_def,
    smallEtalePullbackSquareIso_def, Iso.trans_hom, Iso.symm_hom,
    smallEtaleDerivedPullbackComp_inv, smallEtaleDerivedPullbackComp_hom,
    NatTrans.mapDerivedCategory_comp, Category.assoc]

variable (f : X ⟶ Y)

/-- The pullback square for identity direct images reduces to the two unitors under
the identity comparisons. -/
theorem smallEtaleDerivedPullbackSquareIso_id :
    smallEtaleDerivedPullbackSquareIso (Λ := Λ) (𝟙 Y) f (𝟙 X) f (by simp) =
      isoWhiskerLeft (f.smallEtaleDerivedPullback Λ) X.smallEtaleDerivedPullbackId ≪≫
        rightUnitor _ ≪≫ (leftUnitor _).symm ≪≫
          isoWhiskerRight (Y.smallEtaleDerivedPullbackId).symm (f.smallEtaleDerivedPullback Λ) := by
  refine Iso.ext ?_
  rw [smallEtaleDerivedPullbackSquareIso_hom_eq_comp]
  let e := isoWhiskerRight (Y.smallEtaleDerivedPullbackId (Λ := Λ))
    (f.smallEtaleDerivedPullback Λ) ≪≫ leftUnitor _
  rw [← cancel_mono e.hom]
  have he : e.hom = _ := (smallEtaleDerivedPullbackComp_id_right (Λ := Λ) f).symm
  conv => lhs; rw [he]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← NatTrans.mapDerivedCategory_comp,
    smallEtalePullbackCongr_hom_comp_hom, smallEtaleDerivedPullbackComp_id_left]
  ext K : 2
  simp [e, ← Functor.map_comp]

/-- Changing base along identities gives the identity of total direct image under
the two inverse-image identity comparisons. -/
theorem smallEtaleTotalDirectImageBaseChangeMap_id_base :
    f.smallEtaleTotalDirectImageBaseChangeMap (Λ := Λ) (𝟙 Y) f (𝟙 X) (by simp) =
      whiskerLeft (f.smallEtaleTotalDirectImage Λ) (Y.smallEtaleDerivedPullbackId).hom ≫
        (rightUnitor _).hom ≫ (leftUnitor _).inv ≫
          whiskerRight (X.smallEtaleDerivedPullbackId).inv (f.smallEtaleTotalDirectImage Λ) := by
  rw [smallEtaleTotalDirectImageBaseChangeMap_def, Adjunction.mateEquiv_eq_iff_counit,
    ← smallEtaleDerivedPullbackSquareIso_symm (𝟙 Y) f (𝟙 X) f (by simp),
    smallEtaleDerivedPullbackSquareIso_id]
  intro K
  simp [← (X.smallEtaleDerivedPullbackId (Λ := Λ)).inv.naturality]

/-- Exchanging the direct images of identities gives the identity of inverse image
under the two direct-image identity comparisons. -/
theorem smallEtaleTotalDirectImageBaseChangeMap_id :
    smallEtaleTotalDirectImageBaseChangeMap (Λ := Λ) (𝟙 Y) f (𝟙 X) f (by simp) =
      whiskerRight (Y.smallEtaleTotalDirectImageId).hom (f.smallEtaleDerivedPullback Λ) ≫
        (leftUnitor _).hom ≫ (rightUnitor _).inv ≫
          whiskerLeft (f.smallEtaleDerivedPullback Λ) (X.smallEtaleTotalDirectImageId).inv := by
  rw [smallEtaleTotalDirectImageBaseChangeMap_def, Adjunction.mateEquiv_eq_iff_counit,
    smallEtaleDerivedPullbackSquareIso_id]
  intro K
  simp [smallEtaleDerivedAdjunction_id_counit_app, Category.assoc]

instance (h : f ≫ 𝟙 Y = 𝟙 X ≫ f) :
    IsIso (f.smallEtaleTotalDirectImageBaseChangeMap (Λ := Λ) (𝟙 Y) f (𝟙 X) h) := by
  rw [smallEtaleTotalDirectImageBaseChangeMap_id_base]
  infer_instance

instance (h : 𝟙 X ≫ f = f ≫ 𝟙 Y) :
    IsIso (smallEtaleTotalDirectImageBaseChangeMap (Λ := Λ) (𝟙 Y) f (𝟙 X) f h) := by
  rw [smallEtaleTotalDirectImageBaseChangeMap_id]
  infer_instance

end Hom

end AlgebraicGeometry.Scheme
