/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Bimod.RightPresentation

/-!
# Regular bimodule consumers of the right-free presentation

The arrows and middle unit insertion compute on the carrier of Mathlib’s regular bimodule.
The last examples check restriction to generators and the absolute split after an arbitrary
functor from left modules. No preservation or existence assumptions are imposed on that functor.
-/

public section


open CategoryTheory MonoidalCategory MonObj Limits

universe v u

namespace CategoryTheory.Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (B : Mon C)

example : (rightPresentationD₀ (_root_.Bimod.regular B)).hom = μ[B.X] ▷ B.X := rfl

example : (rightPresentationD₁ (_root_.Bimod.regular B)).hom =
    (α_ B.X B.X B.X).hom ≫ B.X ◁ μ[B.X] := rfl

example : (rightPresentationCommonSection (_root_.Bimod.regular B)).hom =
    ((ρ_ B.X).inv ≫ B.X ◁ η[B.X]) ▷ B.X := by
  rw [rightPresentationCommonSection_hom]
  rfl

example : (rightPresentationProjection (_root_.Bimod.regular B)).hom = μ[B.X] := rfl

example {Y : Bimod B B} (h : rightFree ((toLeftMod B B).obj (_root_.Bimod.regular B)) ⟶ Y)
    (balance : rightPresentationD₀ (_root_.Bimod.regular B) ≫ h =
      rightPresentationD₁ (_root_.Bimod.regular B) ≫ h) :
    μ[B.X] ≫ (((ρ_ B.X).inv ≫ B.X ◁ η[B.X]) ≫ h.hom) = h.hom := by
  have fac := congrArg Bimod.Hom.hom
    (rightPresentationDesc_fac (_root_.Bimod.regular B) (Cofork.ofπ h balance))
  change (_root_.Bimod.regular B).actRight ≫
    (rightPresentationDesc (_root_.Bimod.regular B) (Cofork.ofπ h balance)).hom = h.hom at fac
  rw [rightPresentationDesc_hom] at fac
  exact fac

example {D : Type*} [Category D] (F : Mod C B.X ⥤ D) :
    IsColimit ((rightPresentationSplit (_root_.Bimod.regular B)).map F).asCofork :=
  rightPresentationSplitMapIsColimit (_root_.Bimod.regular B) F

example {D : Type*} [Category D] (F : Mod C B.X ⥤ D)
    (h : Cofork (F.map ((toLeftMod B B).map (rightPresentationD₀ (_root_.Bimod.regular B))))
      (F.map ((toLeftMod B B).map (rightPresentationD₁ (_root_.Bimod.regular B))))) :
    F.map ((toLeftMod B B).map (rightPresentationProjection (_root_.Bimod.regular B))) ≫
      (F.map (rightPresentationSection (_root_.Bimod.regular B)) ≫ h.π) = h.π :=
  rightPresentationMapDesc_fac (_root_.Bimod.regular B) F h

end CategoryTheory.Bimod
