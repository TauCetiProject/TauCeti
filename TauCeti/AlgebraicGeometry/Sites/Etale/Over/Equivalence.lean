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
-/

public section

universe u

open CategoryTheory Limits

section Pullback

variable {C : Type*} [Category* C] [HasPullbacks C] {X Y U W W' : C} (f : X ⟶ Y) (u : U ⟶ Y)

/-- Under `W ×_Y X ≅ W ×_U (U ×_Y X)`, the second projection is the base change of `w : W ⟶ U`. -/
private lemma pullbackRightPullbackFstIso_inv_snd_eq_lift (w : W ⟶ U) :
    (pullbackRightPullbackFstIso u f w).inv ≫ pullback.snd w (pullback.fst u f) =
      pullback.lift (pullback.fst (w ≫ u) f ≫ w) (pullback.snd (w ≫ u) f)
        (by simp [pullback.condition]) := by
  rw [Iso.inv_comp_eq]
  refine pullback.hom_ext ?_ ?_
  · simp [pullback.condition]
  · simp

/-- The isomorphism `W ×_Y X ≅ W ×_U (U ×_Y X)` is natural in the `U`-object `W`. -/
private lemma lift_comp_pullbackRightPullbackFstIso_inv {w : W ⟶ U} {w' : W' ⟶ U} (h : W ⟶ W')
    (hw : h ≫ w' = w) :
    pullback.lift (pullback.fst (w ≫ u) f ≫ h) (pullback.snd (w ≫ u) f)
        (by simp [reassoc_of% hw, pullback.condition]) ≫ (pullbackRightPullbackFstIso u f w').inv =
      (pullbackRightPullbackFstIso u f w).inv ≫
        pullback.lift (pullback.fst w (pullback.fst u f) ≫ h) (pullback.snd w (pullback.fst u f))
          (by simp [hw, pullback.condition]) := by
  rw [Iso.comp_inv_eq]
  refine pullback.hom_ext ?_ ?_ <;> simp

end Pullback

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
  -- both proofs hold because `smallEtaleBaseChange_map_left` is a definitional equality
  NatIso.ofComponents (fun W ↦ MorphismProperty.Over.isoMk
    (pullbackRightPullbackFstIso u f W.hom).symm
      (pullbackRightPullbackFstIso_inv_snd_eq_lift f u W.hom))
    (fun h ↦ MorphismProperty.Over.Hom.ext
      (lift_comp_pullbackRightPullbackFstIso_inv f u h.left (MorphismProperty.Over.w h)))

/-- If base change along `f : X ⟶ Y` is an equivalence from étale `Y`-schemes to étale `X`-schemes,
then for `u : U ⟶ Y` étale, base change along the projection `U ×_Y X ⟶ U` is an equivalence from
étale `U`-schemes to étale `U ×_Y X`-schemes. -/
instance isEquivalence_smallEtaleBaseChange_pullbackFst [f.smallEtaleBaseChange.IsEquivalence] :
    (pullback.fst u f).smallEtaleBaseChange.IsEquivalence :=
  (Functor.isEquivalence_iff_of_iso (f.smallEtaleBaseChangePullbackFstIso u)).1
    ((Etale.mk u).iteratedSliceEquiv.symm.trans
      ((CategoryTheory.Over.post (X := Etale.mk u) f.smallEtaleBaseChange).asEquivalence.trans
        (f.smallEtaleBaseChange.obj (Etale.mk u)).iteratedSliceEquiv)).isEquivalence_functor

end AlgebraicGeometry.Scheme.Hom
