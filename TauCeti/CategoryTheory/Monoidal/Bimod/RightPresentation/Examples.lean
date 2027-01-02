/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Bimod.RightPresentation.Basic

/-!
# Regular bimodule consumers of the right-free presentation

The arrows and middle unit insertion compute on the carrier of Mathlib’s regular bimodule.
The last examples check restriction to generators and the absolute split after an arbitrary
functor from left modules. No preservation or existence assumptions are imposed on that functor.
-/

public section

open CategoryTheory MonoidalCategory MonObj Limits

universe v u

namespace Bimod

open CategoryTheory.Bimod CategoryTheory.Mod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (B : Mon C)

example : (rightPresentationD₀ (_root_.Bimod.regular B)).hom = μ[B.X] ▷ B.X :=
  rightPresentationD₀_hom (_root_.Bimod.regular B)

example : (rightPresentationD₁ (_root_.Bimod.regular B)).hom =
    (α_ B.X B.X B.X).hom ≫ B.X ◁ μ[B.X] :=
  rightPresentationD₁_hom (_root_.Bimod.regular B)

example : (rightPresentationCommonSection (_root_.Bimod.regular B)).hom =
    ((ρ_ B.X).inv ≫ B.X ◁ η[B.X]) ▷ B.X :=
  rightPresentationCommonSection_hom (_root_.Bimod.regular B)

example : (rightPresentationProjection (_root_.Bimod.regular B)).hom = μ[B.X] :=
  rightPresentationProjection_hom (_root_.Bimod.regular B)

/-- The right-free adjunction extends a left-module map into `Y` along the right action. -/
example {Y : _root_.Bimod B B} (f : Mod.regular B.X ⟶ (toLeftMod B B).obj Y) :
    ((rightFreeAdjunction.homEquiv (Mod.regular B.X) Y).symm f).hom = f.hom ▷ B.X ≫ Y.actRight := by
  rw [rightFreeAdjunction_homEquiv_symm_apply, _root_.Bimod.comp_hom', rightFreeMap_hom,
    rightPresentationProjection_hom]

example {Y : _root_.Bimod B B} (h : rightFree ((toLeftMod B B).obj (_root_.Bimod.regular B)) ⟶ Y)
    (balance : rightPresentationD₀ (_root_.Bimod.regular B) ≫ h =
      rightPresentationD₁ (_root_.Bimod.regular B) ≫ h) :
    μ[B.X] ≫ (((ρ_ B.X).inv ≫ B.X ◁ η[B.X]) ≫ h.hom) = h.hom := by
  -- The bimodule descent factorization, read on carriers: `Cofork.π_ofπ` names the cocone map
  -- and `rightPresentationDesc_hom` names the descent as restriction to the generators.
  have fac := congrArg _root_.Bimod.Hom.hom
    (rightPresentationDesc_fac (_root_.Bimod.regular B) (Cofork.ofπ h balance))
  simp only [_root_.Bimod.comp_hom', Cofork.π_ofπ, rightPresentationDesc_hom,
    rightPresentationProjection_hom] at fac
  -- The regular bimodule's carrier and right action are `B.X` and `μ[B.X]` by definition.
  exact fac

example {D : Type*} [Category D] (F : Mod C B.X ⥤ D) :
    IsColimit ((rightPresentationSplit (_root_.Bimod.regular B)).map F).asCofork :=
  ((rightPresentationSplit (_root_.Bimod.regular B)).map F).isCoequalizer

/-- After an arbitrary functor, the transported split descends a cocone by the mapped unit
insertion. -/
example {D : Type*} [Category D] (F : Mod C B.X ⥤ D)
    (h : Cofork (F.map ((toLeftMod B B).map (rightPresentationD₀ (_root_.Bimod.regular B))))
      (F.map ((toLeftMod B B).map (rightPresentationD₁ (_root_.Bimod.regular B))))) :
    F.map ((toLeftMod B B).map (rightPresentationProjection (_root_.Bimod.regular B))) ≫
      (F.map (rightPresentationSection (_root_.Bimod.regular B)) ≫ h.π) = h.π := by
  rw [← rightFreeAdjunction_counit_app, ← rightPresentationSplit_rightSection]
  -- The transported split is `IsSplitCoequalizer.map`, whose descent is the mapped right section
  -- followed by the cocone map.
  exact Cofork.IsColimit.π_desc
    ((rightPresentationSplit (_root_.Bimod.regular B)).map F).isCoequalizer

end Bimod
