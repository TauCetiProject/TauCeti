/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Big.Module
public import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.Morphisms

/-!
# Sections of the pullback of an internal Hom

Let `E` be a finite locally free sheaf and `F` a sheaf of modules on a scheme `Y`. For every
morphism `f : X ⟶ Y`, the global sections of `f^* 𝓗om(E, F)` are the morphisms `f^* E ⟶ f^* F` of
`𝒪_X`-modules (`FiniteLocallyFreeSheaf.pullbackIhomSectionsEquiv`). Under this identification

* the pullback of a morphism `φ : E ⟶ F`, viewed as a global section of `𝓗om(E, F)`, is `f^* φ`
  (`FiniteLocallyFreeSheaf.pullbackIhomSectionsEquiv_pullbackSectionsLE`);
* restricting a section along `b : X' ⟶ X` is pulling the corresponding morphism back along `b`
  (`FiniteLocallyFreeSheaf.pullbackIhomSectionsEquiv_bigSectionsRestrictLE`).

So `(X, f) ↦ Hom(f^* E, f^* F)` is the presheaf of sections of `𝓗om(E, F)` on the schemes over `Y`,
and a question about compatible families of morphisms between pullbacks of `E` and `F` becomes one
about compatible families of sections of a single sheaf.

The identification is natural in `F` and in `E`
(`FiniteLocallyFreeSheaf.pullbackIhomSectionsEquiv_map_ihom_map_app`,
`FiniteLocallyFreeSheaf.pullbackIhomSectionsEquiv_map_pre_app_app`).

## Main definitions

* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackIhomSectionsEquiv`: global sections of
  `f^* 𝓗om(E, F)` are morphisms `f^* E ⟶ f^* F`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Descent

noncomputable section

variable {X X' Y : Scheme.{u}} (E : FiniteLocallyFreeSheaf Y) (f : X ⟶ Y) (F : Y.Modules)

/-- **Global sections of `f^* 𝓗om(E, F)` are the morphisms `f^* E ⟶ f^* F`**, for a finite locally
free sheaf `E` and a sheaf of modules `F` on `Y` and a morphism `f : X ⟶ Y`. -/
def pullbackIhomSectionsEquiv :
    Γ((Scheme.Modules.pullback f).obj ((ihom E.obj).obj F), ⊤) ≃
      ((Scheme.Modules.pullback f).obj E.obj ⟶ (Scheme.Modules.pullback f).obj F) :=
  (unitHomEquivTop _).symm.trans (pullbackIhomHomEquiv E f F)

theorem pullbackIhomSectionsEquiv_apply
    (s : Γ((Scheme.Modules.pullback f).obj ((ihom E.obj).obj F), ⊤)) :
    pullbackIhomSectionsEquiv E f F s = pullbackIhomHomEquiv E f F ((unitHomEquivTop _).symm s) :=
  (rfl)

theorem pullbackIhomSectionsEquiv_symm_apply
    (φ : (Scheme.Modules.pullback f).obj E.obj ⟶ (Scheme.Modules.pullback f).obj F) :
    (pullbackIhomSectionsEquiv E f F).symm φ =
      unitHomEquivTop _ ((pullbackIhomHomEquiv E f F).symm φ) :=
  (rfl)

variable {F} in
/-- `pullbackIhomSectionsEquiv` is natural in the target: the map on sections induced by
postcomposition with `b : F ⟶ F'` on `𝓗om(E, F)` corresponds to postcomposition with `f^* b`. -/
theorem pullbackIhomSectionsEquiv_map_ihom_map_app {F' : Y.Modules} (b : F ⟶ F')
    (s : Γ((Scheme.Modules.pullback f).obj ((ihom E.obj).obj F), ⊤)) :
    pullbackIhomSectionsEquiv E f F'
        (((Scheme.Modules.pullback f).map ((ihom E.obj).map b)).app ⊤ s) =
      pullbackIhomSectionsEquiv E f F s ≫ (Scheme.Modules.pullback f).map b := by
  rw [pullbackIhomSectionsEquiv_apply, pullbackIhomSectionsEquiv_apply]
  exact (congrArg (pullbackIhomHomEquiv E f F') (unitHomEquivTop_symm_comp s _).symm).trans
    (pullbackIhomHomEquiv_comp_map_ihom_map E f b _)

variable {E} in
/-- `pullbackIhomSectionsEquiv` is natural in the source: the map on sections induced by
precomposition with `a : E ⟶ E'` on `𝓗om(E', F)` corresponds to precomposition with `f^* a`. -/
theorem pullbackIhomSectionsEquiv_map_pre_app_app {E' : FiniteLocallyFreeSheaf Y}
    (a : E.obj ⟶ E'.obj) (s : Γ((Scheme.Modules.pullback f).obj ((ihom E'.obj).obj F), ⊤)) :
    pullbackIhomSectionsEquiv E f F
        (((Scheme.Modules.pullback f).map ((pre a).app F)).app ⊤ s) =
      (Scheme.Modules.pullback f).map a ≫ pullbackIhomSectionsEquiv E' f F s := by
  rw [pullbackIhomSectionsEquiv_apply, pullbackIhomSectionsEquiv_apply]
  exact (congrArg (pullbackIhomHomEquiv E f F) (unitHomEquivTop_symm_comp s _).symm).trans
    (pullbackIhomHomEquiv_comp_map_pre_app f F a _)

/-- The pullback along `f` of a morphism `φ : E ⟶ F`, viewed as a global section of `𝓗om(E, F)`,
corresponds to `f^* φ`. -/
theorem pullbackIhomSectionsEquiv_pullbackSectionsLE (φ : E.obj ⟶ F) :
    pullbackIhomSectionsEquiv E f F (f.pullbackSectionsLE _ ⊤ ⊤ f.preimage_top.ge
        (unitHomEquivTop ((ihom E.obj).obj F) (curry' (C := Y.Modules) φ))) =
      (Scheme.Modules.pullback f).map φ := by
  rw [pullbackIhomSectionsEquiv_apply]
  -- The section of `f^* 𝓗om(E, F)` is the pullback of the morphism `curry' φ`.
  exact (congrArg (pullbackIhomHomEquiv E f F)
    ((congrArg (unitHomEquivTop _).symm (f.pullbackSectionsLE_top _ _)).trans
      ((unitHomEquivTop_symm_pullbackSections f _ _).trans
        (congrArg (fun u ↦ (pullbackObjUnitIso f).inv ≫ (Scheme.Modules.pullback f).map u)
          (Equiv.symm_apply_apply _ _))))).trans (pullbackIhomHomEquiv_pullback_map E f F φ)

/-- **Restriction of sections of `𝓗om(E, F)` is pullback of morphisms.** For `b : X' ⟶ X` over `Y`,
with structure morphisms `f` and `f' = b ≫ f`, the restriction of a global section of
`f^* 𝓗om(E, F)` along `b` corresponds to the pullback along `b` of the morphism `f^* E ⟶ f^* F`,
read as a morphism `f'^* E ⟶ f'^* F`. -/
theorem pullbackIhomSectionsEquiv_bigSectionsRestrictLE {f' : X' ⟶ Y} (b : X' ⟶ X)
    (w : b ≫ f = f') (s : Γ((Scheme.Modules.pullback f).obj ((ihom E.obj).obj F), ⊤)) :
    pullbackIhomSectionsEquiv E f' F
        (bigSectionsRestrictLE ((ihom E.obj).obj F) b w ⊤ ⊤ b.preimage_top.ge s) =
      modulesPullHom (pullbackIhomSectionsEquiv E f F s) b f' f' w w := by
  rw [modulesPullHom_eq_pullHom, modulesPseudofunctor_pullHom]
  exact (congrArg (pullbackIhomHomEquiv E f' F)
    (unitHomEquivTop_symm_bigSectionsRestrictLE _ b w s)).trans
      (pullbackIhomHomEquiv_comp E f F b w _)

/-- The inverse form of `pullbackIhomSectionsEquiv_bigSectionsRestrictLE`: the section of the
pullback along `b` of a morphism `φ : f^* E ⟶ f^* F` is the restriction of the section of `φ`. -/
theorem bigSectionsRestrictLE_pullbackIhomSectionsEquiv_symm {f' : X' ⟶ Y} (b : X' ⟶ X)
    (w : b ≫ f = f')
    (φ : (Scheme.Modules.pullback f).obj E.obj ⟶ (Scheme.Modules.pullback f).obj F) :
    bigSectionsRestrictLE ((ihom E.obj).obj F) b w ⊤ ⊤ b.preimage_top.ge
        ((pullbackIhomSectionsEquiv E f F).symm φ) =
      (pullbackIhomSectionsEquiv E f' F).symm (modulesPullHom φ b f' f' w w) := by
  rw [Equiv.eq_symm_apply, pullbackIhomSectionsEquiv_bigSectionsRestrictLE, Equiv.apply_symm_apply]

end

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
