/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExtensionByZero
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Yoneda

/-!
# Extension by zero of free Yoneda module sheaves

For a continuous functor of sites and a morphism of ring sheaves, the pullback of a free
Yoneda module sheaf is free on the image object. The adjunction and the sections
correspondence give `CategoryTheory.Sheaf.pullbackFreeYonedaNatIso`. The specialization
`CategoryTheory.Sheaf.extensionByZeroFreeYonedaNatIso` uses the forgetful functor of a slice.
-/

public section

open CategoryTheory SheafOfModules Opposite

namespace CategoryTheory.Sheaf

noncomputable section

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {D : Type u'} [Category.{v} D] {K : GrothendieckTopology D}
  {F : C ⥤ D} [Functor.IsContinuous F J K]
  (R : Sheaf K RingCat.{v}) {S : Sheaf J RingCat.{v}}
  (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{v} J K).obj R)
  [(SheafOfModules.pushforward.{v} φ).IsRightAdjoint]
  [HasWeakSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
  [HasWeakSheafify K AddCommGrpCat.{v}] [K.WEqualsLocallyBijective AddCommGrpCat.{v}]

/-- Both sources represent sections at the image of the representing object. -/
def pullbackFreeYonedaHomEquiv (V : C) (M : SheafOfModules.{v} R) :
    ((SheafOfModules.pullback.{v} φ).obj
      ((freeYonedaFunctor S).obj V) ⟶ M) ≃
      ((freeYonedaFunctor R).obj (F.obj V) ⟶ M) :=
  ((pullbackPushforwardAdjunction.{v} φ).homEquiv _ M).trans
    ((freeYonedaEquiv S V _).trans (freeYonedaEquiv R (F.obj V) M).symm)

/-- The comparison preserves the section represented by the adjoint transpose. -/
@[simp]
lemma freeYonedaEquiv_pullbackFreeYonedaHomEquiv (V : C) (M : SheafOfModules.{v} R)
    (f : (SheafOfModules.pullback.{v} φ).obj ((freeYonedaFunctor S).obj V) ⟶ M) :
    freeYonedaEquiv R (F.obj V) M (pullbackFreeYonedaHomEquiv R φ V M f) =
      freeYonedaEquiv S V _ ((pullbackPushforwardAdjunction.{v} φ).homEquiv _ M f) :=
  Equiv.apply_symm_apply (freeYonedaEquiv R (F.obj V) M) _

/-- The correspondence respects postcomposition. -/
@[simp]
lemma pullbackFreeYonedaHomEquiv_comp (V : C) {M N : SheafOfModules.{v} R}
    (f : (SheafOfModules.pullback.{v} φ).obj
      ((freeYonedaFunctor S).obj V) ⟶ M)
    (g : M ⟶ N) :
    pullbackFreeYonedaHomEquiv R φ V N (f ≫ g) =
      pullbackFreeYonedaHomEquiv R φ V M f ≫ g := by
  apply (freeYonedaEquiv R (F.obj V) N).injective
  rewrite [freeYonedaEquiv_pullbackFreeYonedaHomEquiv, Adjunction.homEquiv_naturality_right,
    freeYonedaEquiv_comp, freeYonedaEquiv_comp, freeYonedaEquiv_pullbackFreeYonedaHomEquiv]
  exact PresheafOfModules.pushforward_map_app_apply (F := F) (R := R.obj) φ.hom g.val (op V) _

/-- The inverse correspondence respects postcomposition. -/
@[simp]
lemma pullbackFreeYonedaHomEquiv_symm_comp (V : C) {M N : SheafOfModules.{v} R}
    (f : (freeYonedaFunctor R).obj (F.obj V) ⟶ M) (g : M ⟶ N) :
    (pullbackFreeYonedaHomEquiv R φ V N).symm (f ≫ g) =
      (pullbackFreeYonedaHomEquiv R φ V M).symm f ≫ g := by
  apply (pullbackFreeYonedaHomEquiv R φ V N).injective
  rw [pullbackFreeYonedaHomEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The correspondence respects precomposition by maps of representing objects. -/
lemma pullbackFreeYonedaHomEquiv_naturality {V W : C} (i : V ⟶ W)
    (M : SheafOfModules.{v} R)
    (f : (SheafOfModules.pullback.{v} φ).obj
      ((freeYonedaFunctor S).obj W) ⟶ M) :
    pullbackFreeYonedaHomEquiv R φ V M
      ((SheafOfModules.pullback.{v} φ).map
        ((freeYonedaFunctor S).map i) ≫ f) =
      (freeYonedaFunctor R).map (F.map i) ≫ pullbackFreeYonedaHomEquiv R φ W M f := by
  apply (freeYonedaEquiv R (F.obj V) M).injective
  rewrite [freeYonedaEquiv_pullbackFreeYonedaHomEquiv, Adjunction.homEquiv_naturality_left,
    freeYonedaEquiv_naturality, freeYonedaEquiv_naturality,
    freeYonedaEquiv_pullbackFreeYonedaHomEquiv]
  exact PresheafOfModules.pushforward_obj_map_apply (F := F) (R := R.obj) φ.hom M.val i.op _

/-- Pullback carries the free sheaf represented by an object to the free sheaf represented
by its image, naturally in the object. -/
def pullbackFreeYonedaNatIso :
    freeYonedaFunctor S ⋙ SheafOfModules.pullback.{v} φ ≅ F ⋙ freeYonedaFunctor R :=
  NatIso.ofComponents (fun V ↦
    Coyoneda.ext _ _ (fun f ↦ pullbackFreeYonedaHomEquiv R φ V _ f)
      (fun f ↦ (pullbackFreeYonedaHomEquiv R φ V _).symm f)
      (fun f ↦ Equiv.symm_apply_apply _ f) (fun f ↦ Equiv.apply_symm_apply _ f)
      (pullbackFreeYonedaHomEquiv_symm_comp R φ V)) (by
    intro V W i
    -- Coyoneda.ext computes its forward map at the identity by definition.
    change (SheafOfModules.pullback.{v} φ).map ((freeYonedaFunctor S).map i) ≫
        (pullbackFreeYonedaHomEquiv R φ W ((freeYonedaFunctor R).obj (F.obj W))).symm (𝟙 _) =
      (pullbackFreeYonedaHomEquiv R φ V ((freeYonedaFunctor R).obj (F.obj V))).symm (𝟙 _) ≫
        (freeYonedaFunctor R).map (F.map i)
    apply (pullbackFreeYonedaHomEquiv R φ V ((freeYonedaFunctor R).obj (F.obj W))).injective
    rw [pullbackFreeYonedaHomEquiv_naturality, pullbackFreeYonedaHomEquiv_comp,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply, Category.comp_id, Category.id_comp])

/-- Precomposition with the forward map gives the inverse correspondence. -/
@[reassoc]
lemma pullbackFreeYonedaNatIso_hom_app_comp (V : C) {M : SheafOfModules.{v} R}
    (f : (freeYonedaFunctor R).obj (F.obj V) ⟶ M) :
    (pullbackFreeYonedaNatIso R φ).hom.app V ≫ f =
      (pullbackFreeYonedaHomEquiv R φ V M).symm f := by
  -- Coyoneda.ext evaluates the inverse correspondence at the identity by definition.
  change (pullbackFreeYonedaHomEquiv R φ V ((freeYonedaFunctor R).obj (F.obj V))).symm
    (𝟙 _) ≫ f = _
  simp only [← pullbackFreeYonedaHomEquiv_symm_comp, Category.id_comp]

/-- Precomposition with the inverse map gives the forward correspondence. -/
@[reassoc]
lemma pullbackFreeYonedaNatIso_inv_app_comp (V : C) {M : SheafOfModules.{v} R}
    (f : (SheafOfModules.pullback.{v} φ).obj
      ((freeYonedaFunctor S).obj V) ⟶ M) :
    (pullbackFreeYonedaNatIso R φ).inv.app V ≫ f =
      pullbackFreeYonedaHomEquiv R φ V M f := by
  -- Coyoneda.ext evaluates the forward correspondence at the identity by definition.
  change pullbackFreeYonedaHomEquiv R φ V
    ((SheafOfModules.pullback.{v} φ).obj ((freeYonedaFunctor S).obj V)) (𝟙 _) ≫ f = _
  simp only [← pullbackFreeYonedaHomEquiv_comp, Category.id_comp]

/-- Extension by zero sends the free sheaf on a slice object to the free sheaf on its
underlying object, naturally in the slice object. -/
def extensionByZeroFreeYonedaNatIso (U : D)
    [HasWeakSheafify (K.over U) AddCommGrpCat.{v}]
    [(K.over U).WEqualsLocallyBijective AddCommGrpCat.{v}] :
    freeYonedaFunctor (R.over U) ⋙
      SheafOfModules.pullback.{v} (F := Over.forget U) (𝟙 (R.over U)) ≅
      Over.forget U ⋙ freeYonedaFunctor R :=
  R.pullbackFreeYonedaNatIso (F := Over.forget U) (𝟙 (R.over U))

/-- The extension-by-zero comparison specializes the general pullback comparison. -/
lemma extensionByZeroFreeYonedaNatIso_def (U : D)
    [HasWeakSheafify (K.over U) AddCommGrpCat.{v}]
    [(K.over U).WEqualsLocallyBijective AddCommGrpCat.{v}] :
    extensionByZeroFreeYonedaNatIso R U =
      R.pullbackFreeYonedaNatIso (F := Over.forget U) (𝟙 (R.over U)) :=
  (rfl)

end

end CategoryTheory.Sheaf
