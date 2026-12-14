/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

/-!
# Pullback of finitely presented sheaves

Pullback of sheaves of modules along any morphism of schemes preserves finite presentation
(`AlgebraicGeometry.Scheme.Modules.isFinitePresentation_pullback`), so it restricts to an additive
functor `TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.pullback f` on finitely presented
sheaves, whose composite with the inclusion into module sheaves is the ordinary pullback.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf

noncomputable section

variable {X Y : Scheme.{u}}

/-- Pullback of finitely presented sheaves along a morphism of schemes. -/
-- `@[expose]` is forced by dependent typing: without the underlying sheaf of `(pullback f).obj M`
-- reducing definitionally to the pullback of `M`, `pullback_map_hom` does not typecheck.
@[expose]
def pullback (f : X ⟶ Y) : FinitelyPresentedSheaf Y ⥤ FinitelyPresentedSheaf X :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ Scheme.Modules.pullback f)
    (fun M ↦ Scheme.Modules.isFinitePresentation_pullback f M.obj)

/-- Forgetting finite presentation gives the usual pullback, on objects and morphisms. -/
@[simp]
lemma pullback_comp_inclusion (f : X ⟶ Y) :
    pullback f ⋙ ObjectProperty.ι (SheafOfModules.isFinitePresentation X.ringCatSheaf) =
      ObjectProperty.ι (SheafOfModules.isFinitePresentation Y.ringCatSheaf) ⋙
        Scheme.Modules.pullback f :=
  (rfl)

@[simp]
lemma pullback_obj_obj (f : X ⟶ Y) (M : FinitelyPresentedSheaf Y) :
    ((pullback f).obj M).obj = (Scheme.Modules.pullback f).obj M.obj :=
  (rfl)

@[simp]
lemma pullback_map_hom (f : X ⟶ Y) {M N : FinitelyPresentedSheaf Y} (φ : M ⟶ N) :
    ((pullback f).map φ).hom = (Scheme.Modules.pullback f).map φ.hom :=
  (rfl)

/-- Pullback of finitely presented sheaves is additive. -/
instance (f : X ⟶ Y) : (pullback f).Additive := by
  dsimp only [pullback]
  constructor
  intro M N g h
  exact ObjectProperty.hom_ext _
    ((Scheme.Modules.pullback f).map_add (f := g.hom) (g := h.hom))

end

end TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf
