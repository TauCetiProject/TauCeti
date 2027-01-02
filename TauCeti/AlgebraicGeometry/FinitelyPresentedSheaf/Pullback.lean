/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
import TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.Colimits

/-!
# Pullback of finitely presented sheaves

Pullback of sheaves of modules along any morphism of schemes preserves finite presentation
(`AlgebraicGeometry.Scheme.Modules.isFinitePresentation_pullback`), so it restricts to an additive
functor `TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.pullback f` on finitely presented
sheaves, whose composite with the inclusion into module sheaves is the ordinary pullback. It is
right exact (`TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.preservesFiniteColimits_pullback`).
Along a flat morphism it preserves monomorphisms of the underlying module sheaves
(`TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.mono_pullback_map_hom`).
-/

public section

open CategoryTheory Limits AlgebraicGeometry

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

/-- Pullback of finitely presented sheaves is computed on the underlying sheaves of modules. This is
`pullback_obj_obj` with both sides in `X.Modules`. -/
@[simp]
lemma toModules_obj_pullback_obj (f : X ⟶ Y) (M : FinitelyPresentedSheaf Y) :
    (toModules X).obj ((pullback f).obj M) =
      (Scheme.Modules.pullback f).obj ((toModules Y).obj M) :=
  (rfl)

/-- Pullback of a morphism of finitely presented sheaves is computed on the underlying sheaves of
modules. This is `pullback_map_hom` with both sides in `X.Modules`. -/
@[simp]
lemma toModules_map_pullback_map (f : X ⟶ Y) {M N : FinitelyPresentedSheaf Y} (φ : M ⟶ N) :
    (toModules X).map ((pullback f).map φ) =
      (Scheme.Modules.pullback f).map ((toModules Y).map φ) :=
  (rfl)

/-- Pullback of finitely presented sheaves along any morphism is right exact: finite colimits of
finitely presented sheaves are computed in the category of all sheaves of modules, where pullback is
a left adjoint. -/
instance preservesFiniteColimits_pullback (f : X ⟶ Y) : PreservesFiniteColimits (pullback f) :=
  have : PreservesFiniteColimits (pullback f ⋙ toModules X) :=
    preservesFiniteColimits_of_natIso
      (NatIso.ofComponents (fun M ↦ eqToIso (toModules_obj_pullback_obj f M).symm) :
        toModules Y ⋙ Scheme.Modules.pullback f ≅ pullback f ⋙ toModules X)
  preservesFiniteColimits_of_reflects_of_preserves (pullback f) (toModules X)

/-- Pullback of finitely presented sheaves is additive. -/
instance (f : X ⟶ Y) : (pullback f).Additive := by
  dsimp only [pullback]
  constructor
  intro M N g h
  exact ObjectProperty.hom_ext _
    ((Scheme.Modules.pullback f).map_add (f := g.hom) (g := h.hom))

/-- Pullback of finitely presented sheaves along a flat morphism preserves monomorphisms of the
underlying module sheaves. -/
lemma mono_pullback_map_hom (f : X ⟶ Y) [Flat f] {M N : FinitelyPresentedSheaf Y} (φ : M ⟶ N)
    [Mono φ.hom] : Mono ((pullback f).map φ).hom := by
  -- The binder's instance is in `SheafOfModules`; restate it in `Scheme.Modules`, where pullback
  -- along a flat morphism preserves monomorphisms.
  have : Mono (C := Y.Modules) φ.hom := ‹_›
  rw [pullback_map_hom]
  exact Functor.map_mono (Scheme.Modules.pullback f) (C := Y.Modules) φ.hom

end

end TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf
