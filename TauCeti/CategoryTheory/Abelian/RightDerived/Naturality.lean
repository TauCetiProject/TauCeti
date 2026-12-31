/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.RightDerived

/-!
# Naturality of the derived composition comparison

Two squares identifying `F ⋙ Gᵢ` with `H ⋙ Pᵢ` can be related by transformations of the
outer functors `Gᵢ` and `Pᵢ`. If the squares commute with these transformations, then the
isomorphisms `Functor.rightDerivedCompIso` commute with the induced transformations as well.
In particular this lets one assemble comparisons for individual evaluation functors into
a comparison of presheaves.
-/

public section

namespace CategoryTheory.Functor

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
  [Abelian C] [Abelian D] [Abelian C'] [Abelian D']
  [HasInjectiveResolutions C] [HasInjectiveResolutions C']
  (F : C ⥤ D) [F.Additive] {G₁ G₂ : D ⥤ D'}
  [G₁.Additive] [G₂.Additive] [G₁.PreservesHomology] [G₂.PreservesHomology]
  (H : C ⥤ C') [H.Additive] [H.PreservesInjectiveObjects] [H.PreservesHomology]
  {P₁ P₂ : C' ⥤ D'} [P₁.Additive] [P₂.Additive]

/-- The comparison of right derived functors for a commutative square is natural
in compatible transformations of its two outer functors. -/
@[reassoc]
theorem rightDerivedCompIso_hom_naturality
    (e₁ : F ⋙ G₁ ≅ H ⋙ P₁) (e₂ : F ⋙ G₂ ≅ H ⋙ P₂)
    (α : G₁ ⟶ G₂) (β : P₁ ⟶ P₂)
    (h : whiskerLeft F α ≫ e₂.hom = e₁.hom ≫ whiskerLeft H β) (n : ℕ) :
    whiskerLeft (F.rightDerived n) α ≫ (F.rightDerivedCompIso G₂ H P₂ e₂ n).hom =
      (F.rightDerivedCompIso G₁ H P₁ e₁ n).hom ≫ whiskerLeft H (β.rightDerived n) := by
  ext X
  let I := injectiveResolution X
  let K := (F.mapHomologicalComplex _).obj I.cocomplex
  let J := H.mapInjectiveResolution I
  let E₁ : (G₁.mapHomologicalComplex _).obj K ≅
      (P₁.mapHomologicalComplex _).obj J.cocomplex :=
    (mapHomologicalComplexCompIso e₁ _).app I.cocomplex ≪≫
      ((mapHomologicalComplexCompIso (Iso.refl (H ⋙ P₁)) _).app I.cocomplex).symm
  let E₂ : (G₂.mapHomologicalComplex _).obj K ≅
      (P₂.mapHomologicalComplex _).obj J.cocomplex :=
    (mapHomologicalComplexCompIso e₂ _).app I.cocomplex ≪≫
      ((mapHomologicalComplexCompIso (Iso.refl (H ⋙ P₂)) _).app I.cocomplex).symm
  have comm : (NatTrans.mapHomologicalComplex α _).app K ≫ E₂.hom =
      E₁.hom ≫ (NatTrans.mapHomologicalComplex β _).app J.cocomplex := by
    ext i
    simpa [E₁, E₂, K, J, mapInjectiveResolution] using congr_app h (I.cocomplex.X i)
  simp only [NatTrans.comp_app, whiskerLeft_app]
  rw [← Iso.app_hom, ← Iso.app_hom,
    rightDerivedCompIso_app_injectiveResolution _ _ _ _ e₂ I,
    rightDerivedCompIso_app_injectiveResolution _ _ _ _ e₁ I]
  -- Expand the composite isomorphisms together: the target complexes of E₁ and E₂
  -- are written via the composite functors, while the resolution comparison uses J.
  change α.app _ ≫ G₂.map (I.isoRightDerivedObj F n).hom ≫
      (G₂.mapHomologicalComplexCompHomologyFunctorIso _ n).inv.app K ≫
      HomologicalComplex.homologyMap E₂.hom n ≫ (J.isoRightDerivedObj P₂ n).inv =
    (G₁.map (I.isoRightDerivedObj F n).hom ≫
      (G₁.mapHomologicalComplexCompHomologyFunctorIso _ n).inv.app K ≫
      HomologicalComplex.homologyMap E₁.hom n ≫ (J.isoRightDerivedObj P₁ n).inv) ≫ _
  simp only [Category.assoc, ← α.naturality_assoc,
    InjectiveResolution.isoRightDerivedObj_inv_comp_rightDerived_app,
    HomologicalComplex.homologyFunctor_obj]
  rw [NatTrans.app_homology_comp_mapHomologicalComplexCompHomologyFunctorIso_inv_app_assoc
    _ n α K, ← HomologicalComplex.homologyMap_comp_assoc, comm,
    HomologicalComplex.homologyMap_comp_assoc]

end CategoryTheory.Functor
