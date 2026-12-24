/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.InternalHom
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.FunctorOfPoints

/-!
# Pullback of points of the internal-Hom bundle

Precomposition on the points of the internal-Hom bundle is pullback of bundle maps, using
the canonical comparison between composite and successive pullback.
-/

public section

open CategoryTheory MonoidalClosed

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry Scheme.Modules

universe u

variable {X Y Z : Scheme.{u}}

/-- The points-to-morphisms equivalence of the internal-Hom bundle takes precomposition to
pullback of module maps. The composite-pullback isomorphism transports both endpoints. -/
theorem totalSpaceIhomHomEquiv_comp (E F : FiniteLocallyFreeSheaf Z)
    (q : Y ⟶ Z) (g : X ⟶ Y) {q' : X ⟶ Z} (h : g ≫ q = q')
    (t : Over.mk q ⟶ (MorphismProperty.Over.forget _ _ Z).obj
      ((totalSpaceScheme Z).obj ((ihom E).obj F))) :
    totalSpaceIhomHomEquiv E F (Over.mk q') (Over.homMk (V := Over.mk q) g h ≫ t) =
      ((pullbackComp g q ≪≫ pullbackCongr h).inv.app E.obj) ≫
        (pullback g).map (totalSpaceIhomHomEquiv E F (Over.mk q) t) ≫
      ((pullbackComp g q ≪≫ pullbackCongr h).hom.app F.obj) := by
  -- The section of `q'^* 𝓗om(E, F)` of `g ≫ t` is the pullback along `g` of the section of `t`.
  have hs := totalSpaceHomEquiv_comp ((ihom E).obj F) (Over.homMk (V := Over.mk q) g h :
    Over.mk q' ⟶ Over.mk q) t
  have key {W : Scheme.{u}} (p : W ⟶ Z) (s : Over.mk p ⟶ (MorphismProperty.Over.forget _ _ Z).obj
      ((totalSpaceScheme Z).obj ((ihom E).obj F))) : totalSpaceIhomHomEquiv E F (Over.mk p) s =
      E.pullbackIhomHomEquiv p F.obj (totalSpaceHomEquiv ((ihom E).obj F) (Over.mk p) s) :=
    (totalSpaceIhomHomEquiv_apply E F (Over.mk p) s).trans
      (E.pullbackIhomHomEquiv_apply p F.obj _).symm
  refine (key q' _).trans <| (congrArg (E.pullbackIhomHomEquiv q' F.obj) hs).trans <|
    (E.pullbackIhomHomEquiv_comp q F.obj g h _).trans <| Eq.trans ?_ <|
      congrArg (fun φ ↦ _ ≫ (pullback g).map φ ≫ _) (key q t).symm
  simp

end TauCeti.AlgebraicGeometry
