/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.CategoryTheory.Limits.Shapes.Products

/-!
# Pulling back frames of modules

A frame of a module `M` on a scheme `Y` is a family of morphisms `𝒪_Y ⟶ M` that exhibits `M` as the
coproduct of copies of `𝒪_Y`. Its pullback along a morphism `f : X ⟶ Y` is a frame of `f^* M`
(`AlgebraicGeometry.Scheme.Hom.isColimitCofanPullback`). The family may be infinite.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.Hom

open Scheme.Modules

/-- If `M` is the coproduct of copies of `𝒪_Y` along `u i : 𝒪_Y ⟶ M`, then `f^* M` is the coproduct
of copies of `𝒪_X` along the pullbacks `𝒪_X ≅ f^* 𝒪_Y ⟶ f^* M` of the `u i`. -/
def isColimitCofanPullback {X Y : Scheme.{u}} (f : X ⟶ Y) {ι : Type*} {M : Y.Modules}
    {u : ι → (𝟙_ Y.Modules ⟶ M)} (hu : IsColimit (Cofan.mk M u)) :
    IsColimit (Cofan.mk (f := fun _ ↦ 𝟙_ X.Modules) ((Modules.pullback f).obj M) fun i ↦
      (pullbackObjUnitIso f).inv ≫ (Modules.pullback f).map (u i)) :=
  Cofan.isColimitOfEquiv _ (isColimitCofanMkObjOfIsColimit (Modules.pullback f) _ _ hu)
    (Equiv.refl ι) fun _ ↦ (pullbackObjUnitIso f).symm

end AlgebraicGeometry.Scheme.Hom
