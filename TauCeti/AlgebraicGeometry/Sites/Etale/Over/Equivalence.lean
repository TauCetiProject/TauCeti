/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Over.Basic

/-!
# Base change of an equivalence of small étale sites along an étale morphism

Let `f : X ⟶ Y` be a morphism of schemes and `u : U ⟶ Y` an étale morphism. Étale `U`-schemes are
the objects of `Y.Etale` over `U`, and étale `U ×_Y X`-schemes are the objects of `X.Etale` over
`U ×_Y X`. Under these identifications, base change along the projection `U ×_Y X ⟶ U` is the
functor on slices induced by base change along `f`
(`AlgebraicGeometry.Scheme.Hom.smallEtaleBaseChangePullbackFstIso`). So if base change along `f` is
an equivalence from étale `Y`-schemes to étale `X`-schemes, then base change along `U ×_Y X ⟶ U` is
an equivalence from étale `U`-schemes to étale `U ×_Y X`-schemes
(`AlgebraicGeometry.Scheme.Hom.isEquivalence_smallEtaleBaseChange_pullbackFst`).

Both are the case of étale morphisms of statements about an arbitrary morphism property,
`CategoryTheory.MorphismProperty.Over.iteratedSlicePullbackIso` and
`CategoryTheory.MorphismProperty.Over.isEquivalence_pullback_fst`.
-/

public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y U : Scheme.{u}} (f : X ⟶ Y) (u : U ⟶ Y) [Etale u]

/-- For `u : U ⟶ Y` étale, base change along the projection `U ×_Y X ⟶ U` is the functor
`Over U ⥤ Over (U ×_Y X)` induced by base change along `f : X ⟶ Y`. On an étale `U`-scheme `W` it is
the isomorphism `W ×_Y X ≅ W ×_U (U ×_Y X)`. -/
noncomputable def smallEtaleBaseChangePullbackFstIso :
    (Etale.mk u).iteratedSliceEquiv.inverse ⋙
        CategoryTheory.Over.post (X := Etale.mk u) f.smallEtaleBaseChange ⋙
          (f.smallEtaleBaseChange.obj (Etale.mk u)).iteratedSliceEquiv.functor ≅
      (pullback.fst u f).smallEtaleBaseChange :=
  MorphismProperty.Over.iteratedSlicePullbackIso f (Etale.mk u)

@[simp]
lemma smallEtaleBaseChangePullbackFstIso_hom_app_left (W : U.Etale) :
    ((f.smallEtaleBaseChangePullbackFstIso u).hom.app W).left =
      (pullbackRightPullbackFstIso u f W.hom).inv :=
  MorphismProperty.Over.iteratedSlicePullbackIso_hom_app_left f (Etale.mk u) W

@[simp]
lemma smallEtaleBaseChangePullbackFstIso_inv_app_left (W : U.Etale) :
    ((f.smallEtaleBaseChangePullbackFstIso u).inv.app W).left =
      (pullbackRightPullbackFstIso u f W.hom).hom :=
  MorphismProperty.Over.iteratedSlicePullbackIso_inv_app_left f (Etale.mk u) W

/-- If base change along `f : X ⟶ Y` is an equivalence from étale `Y`-schemes to étale `X`-schemes,
then for `u : U ⟶ Y` étale, base change along the projection `U ×_Y X ⟶ U` is an equivalence from
étale `U`-schemes to étale `U ×_Y X`-schemes. -/
instance isEquivalence_smallEtaleBaseChange_pullbackFst [f.smallEtaleBaseChange.IsEquivalence] :
    (pullback.fst u f).smallEtaleBaseChange.IsEquivalence :=
  -- the instance is passed explicitly, since instance search does not unfold `smallEtaleBaseChange`
  @MorphismProperty.Over.isEquivalence_pullback_fst _ _ _ _ _ _ _ _ f _ (Etale.mk u)
    ‹f.smallEtaleBaseChange.IsEquivalence›

end AlgebraicGeometry.Scheme.Hom
