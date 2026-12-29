/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Exchange
public import TauCeti.AlgebraicGeometry.Sites.Etale.Derived.Exchange
public import TauCeti.AlgebraicGeometry.Sites.Etale.DirectImage.BaseChange

/-!
# Degree-zero comparison for derived exchange on small étale sites

On a module sheaf placed in degree zero, taking degree-zero cohomology of the derived
exchange map recovers the ordinary exchange map. The identifications use exactness
of inverse image and left exactness of direct image.
-/

public section

open CategoryTheory DerivedCategory Functor

universe u w₁ w₂ w₃ w₄

namespace AlgebraicGeometry.Scheme.Hom

variable {Λ : Type u} [Ring Λ]
  {X Y X' Y' : Scheme.{u}}
  [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₃} (Sheaf (smallEtaleTopology X') (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₄} (Sheaf (smallEtaleTopology Y') (ModuleCat.{u} Λ))]
  (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
  (h : f' ≫ g = g' ≫ f)

/-- On a module sheaf placed in degree zero, the derived exchange map induces the ordinary
exchange map on degree-zero cohomology under the source and target comparison isomorphisms. -/
@[reassoc]
theorem homologyFunctor_map_smallEtaleTotalDirectImageBaseChangeMap_app_singleFunctor_obj
    (M : Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)) :
    (rightDerivedFunctorCompMapDerivedCategoryHomologyZeroIso
        (f.smallEtalePushforward (ModuleCat.{u} Λ))
        (g.smallEtalePullback (ModuleCat.{u} Λ))).hom.app M ≫
      (homologyFunctor (Sheaf (smallEtaleTopology Y') (ModuleCat.{u} Λ)) 0).map
        ((f.smallEtaleTotalDirectImageBaseChangeMap (Λ := Λ) g f' g' h).app
          ((singleFunctor _ 0).obj M)) =
    (f.smallEtalePushforwardBaseChangeMap g f' g' (ModuleCat.{u} Λ) h).app M ≫
      (mapDerivedCategoryCompRightDerivedFunctorHomologyZeroIso
        (g'.smallEtalePullback (ModuleCat.{u} Λ))
        (f'.smallEtalePushforward (ModuleCat.{u} Λ))).hom.app M := by
  let A := ModuleCat.{u} Λ
  let α := (f.smallEtalePullbackSquareIso g f' g' A h).hom
  let a := f.smallEtaleAdjunction A
  let a' := f'.smallEtaleAdjunction A
  have hOrdinary :
      (f.smallEtalePushforwardBaseChangeMap g f' g' A h).app M =
        (mateEquiv a a' α).app M := by
    apply (a'.homEquiv _ _).symm.injective
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit,
      smallEtalePushforwardBaseChangeMap_counit_app, mateEquiv_counit]
  rw [smallEtaleTotalDirectImageBaseChangeMap_def, smallEtaleDerivedPullbackSquareIso_hom,
    hOrdinary]
  exact TwoSquare.homologyFunctor_map_mateEquiv_mapDerivedCategory_app_singleFunctor_obj α a a' M

end AlgebraicGeometry.Scheme.Hom
