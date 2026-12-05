/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.OfIso

/-!
# Product of torsors under abelian sheaves

The product of a torsor under the multiplicative group of an abelian sheaf `F` and one
under that of `H` is a torsor under the multiplicative group of `F ⨯ H`.
Its sections are pairs and the product group acts componentwise.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite

universe u v w

namespace CategoryTheory.Sheaf.Torsor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

private def abelianGroupProductIso (F H : Sheaf J AddCommGrpCat.{w}) :
    (abelianSheafToGrpSheaf J).obj (F ⨯ H) ≅
      (abelianSheafToGrpSheaf J).obj F ⊗ (abelianSheafToGrpSheaf J).obj H :=
  (fullyFaithfulSheafToPresheaf J GrpCat.{w}).preimageIso
    (NatIso.ofComponents (fun U ↦ (pairGroupEquiv F H U).toGrpIso) fun f ↦ by
      ext a
      exact pairGroupEquiv_map F H _ f a)

variable {F H : Sheaf J AddCommGrpCat.{w}}
  (P : Torsor ((abelianSheafToGrpSheaf J).obj F))
  (Q : Torsor ((abelianSheafToGrpSheaf J).obj H))

/-- The product of two torsors, with coefficients in the product of their abelian sheaves. -/
def abelianProd : Torsor ((abelianSheafToGrpSheaf J).obj (F ⨯ H)) :=
  (P.prod Q).ofIso (abelianGroupProductIso F H).symm

/-- The underlying sheaf of the abelian product is the pointwise product of the two sheaves. -/
def abelianProdSheafIso : (P.abelianProd Q).sheaf ≅ P.sheaf ⊗ Q.sheaf :=
  ((P.prod Q).ofIsoSheafIso (abelianGroupProductIso F H).symm).symm

/-- Sections of the abelian product are pairs of sections of its factors. -/
def abelianProdSectionsEquiv (U : Cᵒᵖ) :
    (P.abelianProd Q).sheaf.obj.obj U ≃ P.sheaf.obj.obj U × Q.sheaf.obj.obj U :=
  (((sheafToPresheaf J (Type w) ⋙ (evaluation Cᵒᵖ (Type w)).obj U).mapIso
    (P.abelianProdSheafIso Q))).toEquiv

/-- The section comparison as a natural transformation to the pointwise product. -/
def abelianProdToPair : (P.abelianProd Q).sheaf.obj ⟶
    FunctorToTypes.prod P.sheaf.obj Q.sheaf.obj :=
  (P.abelianProdSheafIso Q).hom.hom

/-- The pointwise product comparison evaluates to the section comparison. -/
@[simp]
theorem abelianProdToPair_app (U : Cᵒᵖ) (p : (P.abelianProd Q).sheaf.obj.obj U) :
    (P.abelianProdToPair Q).app U p =
      P.abelianProdSectionsEquiv Q U p := (rfl)

/-- The section comparison takes the product action to componentwise scalar multiplication. -/
@[simp]
theorem abelianProdSectionsEquiv_smul (U : Cᵒᵖ)
    (a : ((abelianSheafToGrpSheaf J).obj (F ⨯ H)).obj.obj U)
    (p : (P.abelianProd Q).sheaf.obj.obj U) :
    P.abelianProdSectionsEquiv Q U (a • p) =
      ((pairGroupEquiv F H U a).1 • (P.abelianProdSectionsEquiv Q U p).1,
        (pairGroupEquiv F H U a).2 • (P.abelianProdSectionsEquiv Q U p).2) :=
  ((P.prod Q).ofIsoSheafIso_inv_app_smul (abelianGroupProductIso F H).symm U a p).trans
    ((P.prod_smul Q) _ _)

/-- The first projection from the underlying sheaf of the abelian product. -/
def abelianProdFst : (P.abelianProd Q).sheaf ⟶ P.sheaf :=
  (P.abelianProdSheafIso Q).hom ≫ ObjectProperty.homMk FunctorToTypes.prod.fst

/-- The second projection from the underlying sheaf of the abelian product. -/
def abelianProdSnd : (P.abelianProd Q).sheaf ⟶ Q.sheaf :=
  (P.abelianProdSheafIso Q).hom ≫ ObjectProperty.homMk FunctorToTypes.prod.snd

/-- The first projection returns the first entry of the pair of sections. -/
@[simp]
theorem abelianProdFst_hom_app (U : Cᵒᵖ) (p : (P.abelianProd Q).sheaf.obj.obj U) :
    (P.abelianProdFst Q).hom.app U p = (P.abelianProdSectionsEquiv Q U p).1 := (rfl)

/-- The second projection returns the second entry of the pair of sections. -/
@[simp]
theorem abelianProdSnd_hom_app (U : Cᵒᵖ) (p : (P.abelianProd Q).sheaf.obj.obj U) :
    (P.abelianProdSnd Q).hom.app U p = (P.abelianProdSectionsEquiv Q U p).2 := (rfl)

end CategoryTheory.Sheaf.Torsor
