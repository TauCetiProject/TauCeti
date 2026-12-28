/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.Pullback
import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Coherence
import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Evaluation
import TauCeti.CategoryTheory.Monoidal.Closed.Curry

/-!
# Morphisms between pullbacks as sections of an internal Hom

Let `E` be a finite locally free sheaf and `F` a sheaf of modules on a scheme `Y`. The formation of
`𝓗om(E, F)` commutes with pullback along every morphism `f : X ⟶ Y`
(`FiniteLocallyFreeSheaf.pullbackIhomIso`), so morphisms `𝒪_X ⟶ f^* 𝓗om(E, F)` are the morphisms
`f^* E ⟶ f^* F` of `𝒪_X`-modules (`FiniteLocallyFreeSheaf.pullbackIhomHomEquiv`). The correspondence
is natural in `E` and `F`, carries the pullback of the section of a morphism `φ : E ⟶ F` to `f^* φ`,
and is compatible with further pullback along `b : X' ⟶ X`.

## Main definitions

* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackIhomHomEquiv`: morphisms
  `𝒪_X ⟶ f^* 𝓗om(E, F)` are morphisms `f^* E ⟶ f^* F`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules

noncomputable section

variable {X X' Y : Scheme.{u}} (E : FiniteLocallyFreeSheaf Y) (f : X ⟶ Y) (F : Y.Modules)

/-- For a finite locally free sheaf `E` on `Y`, a sheaf of modules `F` on `Y` and `f : X ⟶ Y`,
morphisms `𝒪_X ⟶ f^* 𝓗om(E, F)` are morphisms `f^* E ⟶ f^* F`: the base-change isomorphism
`f^* 𝓗om(E, F) ≅ 𝓗om(f^* E, f^* F)` followed by uncurrying. -/
def pullbackIhomHomEquiv :
    (𝟙_ X.Modules ⟶ (Scheme.Modules.pullback f).obj ((ihom E.obj).obj F)) ≃
      ((Scheme.Modules.pullback f).obj E.obj ⟶ (Scheme.Modules.pullback f).obj F) :=
  ((Iso.refl _).homCongr ((pullbackIhomIso E f).app F)).trans curryHomEquiv'.symm

theorem pullbackIhomHomEquiv_apply
    (s : 𝟙_ X.Modules ⟶ (Scheme.Modules.pullback f).obj ((ihom E.obj).obj F)) :
    pullbackIhomHomEquiv E f F s =
      uncurry' (s ≫ ((Scheme.Modules.pullback f).ihomComparison E.obj).app F) := by
  simp [pullbackIhomHomEquiv]

theorem pullbackIhomHomEquiv_symm_apply
    (φ : (Scheme.Modules.pullback f).obj E.obj ⟶ (Scheme.Modules.pullback f).obj F) :
    (pullbackIhomHomEquiv E f F).symm φ = curry' φ ≫ (pullbackIhomIso E f).inv.app F := by
  simp [pullbackIhomHomEquiv]

/-- The pullback of the section `𝒪_Y ⟶ 𝓗om(E, F)` of a morphism `φ : E ⟶ F` corresponds to
`f^* φ`. -/
theorem pullbackIhomHomEquiv_pullback_map (φ : E.obj ⟶ F) :
    pullbackIhomHomEquiv E f F ((pullbackObjUnitIso f).inv ≫
      (Scheme.Modules.pullback f).map (curry' φ)) = (Scheme.Modules.pullback f).map φ := by
  rw [pullbackIhomHomEquiv_apply, Category.assoc, ← Scheme.Hom.pullback_map_uncurry',
    uncurry'_curry']

variable {F} in
/-- `pullbackIhomHomEquiv` is natural in the target: postcomposition with `b : F ⟶ F'` on
`𝓗om(E, F)` corresponds to postcomposition with `f^* b`. -/
theorem pullbackIhomHomEquiv_comp_map_ihom_map {F' : Y.Modules} (b : F ⟶ F')
    (s : 𝟙_ X.Modules ⟶ (Scheme.Modules.pullback f).obj ((ihom E.obj).obj F)) :
    pullbackIhomHomEquiv E f F' (s ≫ (Scheme.Modules.pullback f).map ((ihom E.obj).map b)) =
      pullbackIhomHomEquiv E f F s ≫ (Scheme.Modules.pullback f).map b := by
  have h := ((Scheme.Modules.pullback f).ihomComparison E.obj).naturality b
  dsimp only [Functor.comp_map] at h
  rw [pullbackIhomHomEquiv_apply, pullbackIhomHomEquiv_apply, Category.assoc, h,
    ← uncurry'_natural_right, Category.assoc]

variable {E} in
/-- `pullbackIhomHomEquiv` is natural in the source: precomposition with `a : E ⟶ E'` on
`𝓗om(E', F)` corresponds to precomposition with `f^* a`. -/
theorem pullbackIhomHomEquiv_comp_map_pre_app {E' : FiniteLocallyFreeSheaf Y} (a : E.obj ⟶ E'.obj)
    (s : 𝟙_ X.Modules ⟶ (Scheme.Modules.pullback f).obj ((ihom E'.obj).obj F)) :
    pullbackIhomHomEquiv E f F (s ≫ (Scheme.Modules.pullback f).map ((pre a).app F)) =
      (Scheme.Modules.pullback f).map a ≫ pullbackIhomHomEquiv E' f F s := by
  apply curry'_injective
  rw [pullbackIhomHomEquiv_apply, pullbackIhomHomEquiv_apply, curry'_uncurry', ← curry'_pre_app,
    curry'_uncurry', Category.assoc, Category.assoc,
    (Scheme.Modules.pullback f).map_pre_app_comp_ihomComparison_app a F]

/-- `pullbackIhomHomEquiv` is compatible with composition: for `b : X' ⟶ X` over `Y`, with structure
morphisms `f` and `f' = b ≫ f`, the pullback along `b` of a section of `f^* 𝓗om(E, F)` corresponds
to the pullback along `b` of its morphism `f^* E ⟶ f^* F`, read as a morphism
`f'^* E ⟶ f'^* F`. -/
theorem pullbackIhomHomEquiv_comp {f' : X' ⟶ Y} (b : X' ⟶ X) (w : b ≫ f = f')
    (s : 𝟙_ X.Modules ⟶ (Scheme.Modules.pullback f).obj ((ihom E.obj).obj F)) :
    pullbackIhomHomEquiv E f' F ((pullbackObjUnitIso b).inv ≫
        (Scheme.Modules.pullback b).map s ≫
          (Scheme.Modules.pullbackComp b f).hom.app ((ihom E.obj).obj F) ≫
            (pullbackCongr w).hom.app ((ihom E.obj).obj F)) =
      (pullbackCongr w).inv.app E.obj ≫ (Scheme.Modules.pullbackComp b f).inv.app E.obj ≫
        (Scheme.Modules.pullback b).map (pullbackIhomHomEquiv E f F s) ≫
          (Scheme.Modules.pullbackComp b f).hom.app F ≫ (pullbackCongr w).hom.app F := by
  subst w
  simp only [pullbackCongr_refl, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app, Category.comp_id,
    Category.id_comp]
  -- Compare the curried forms: both are the pulled-back section followed by the comparisons of
  -- internal Hom along `f` and then `b`, which compose to the comparison along `b ≫ f`.
  apply curry'_injective
  rw [pullbackIhomHomEquiv_apply, pullbackIhomHomEquiv_apply, curry'_uncurry', ← curry'_pre_app,
    ← curry'_ihom_map, Scheme.Hom.pullback_map_uncurry', curry'_uncurry']
  have hpre : (pre ((Scheme.Modules.pullbackComp b f).hom.app E.obj)).app
        ((Scheme.Modules.pullback (b ≫ f)).obj F) ≫
      (pre ((Scheme.Modules.pullbackComp b f).inv.app E.obj)).app
        ((Scheme.Modules.pullback (b ≫ f)).obj F) = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id_app, pre_id, NatTrans.id_app]
  simp only [Functor.map_comp, Functor.comp_obj, Category.assoc]
  rw [pullback_ihomComparison_comp_assoc b f E.obj F, hpre, Category.comp_id]

end

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
