/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback

import TauCeti.AlgebraicGeometry.Sites.Etale.BaseChange

/-!
# Inverse image along étale morphisms and restriction

For an étale morphism `j : X ⟶ Y`, the inverse image `j^*` of sheaves on the small étale site is
restriction along `j.smallEtaleMap : X.Etale ⥤ Y.Etale`, through
`j.smallEtalePullbackIsoMapPushforward`. The functors `smallEtaleMap` compose strictly on
underlying schemes, and so do the restrictions along them. This file shows that the comparisons
`(𝟙 X)^* ≅ 𝟭` and `(j ≫ k)^* ≅ k^* ⋙ j^*` of inverse images correspond to these comparisons of
restrictions.

## Main results

* `smallEtalePullbackId_hom_eq`: the comparison for `𝟙 X`.
* `smallEtalePullbackComp_hom_comp_smallEtalePullbackIsoMapPushforward`: the comparison for a
  composite.
-/

public section

universe u

open CategoryTheory Functor Limits

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y Z : Scheme.{u}} (A : Type*) [Category* A]

/-- The identification of `j^*` with restriction is the uniqueness of left adjoints of `j_*`. -/
private theorem conjugateEquiv_smallEtalePullbackIsoMapPushforward_hom (j : X ⟶ Y) [Etale j] :
    conjugateEquiv (j.smallEtaleMapBaseChangeAdj.sheafPushforwardContinuous
        (smallEtaleTopology X) (smallEtaleTopology Y)) (j.smallEtaleAdjunction A)
      (j.smallEtalePullbackIsoMapPushforward A).hom = 𝟙 _ := by
  simp [smallEtalePullbackIsoMapPushforward, Adjunction.sheafPullbackIso_eq_leftAdjointUniq,
    Adjunction.leftAdjointUniq]

/-- On the étale sites, the adjunctions `smallEtaleMap ⊣ smallEtaleBaseChange` turn
`smallEtaleMapComp j k` into `smallEtaleBaseChangeComp j k`. -/
private theorem unit_comp_map_mapComp_comp_counit (j : X ⟶ Y) (k : Y ⟶ Z) [Etale j] [Etale k]
    (V : Z.Etale) :
    (j ≫ k).smallEtaleMapBaseChangeAdj.unit.app
        (j.smallEtaleBaseChange.obj (k.smallEtaleBaseChange.obj V)) ≫
      (j ≫ k).smallEtaleBaseChange.map ((smallEtaleMapComp j k).hom.app
        (j.smallEtaleBaseChange.obj (k.smallEtaleBaseChange.obj V))) ≫
      (j ≫ k).smallEtaleBaseChange.map (k.smallEtaleMap.map
        (j.smallEtaleMapBaseChangeAdj.counit.app (k.smallEtaleBaseChange.obj V))) ≫
      (j ≫ k).smallEtaleBaseChange.map (k.smallEtaleMapBaseChangeAdj.counit.app V) =
    (smallEtaleBaseChangeComp j k).inv.app V := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  refine (Adjunction.homEquiv_unit _ _ _ _).symm.trans ((Adjunction.homEquiv_apply_eq _ _ _).mpr ?_)
  rw [Adjunction.homEquiv_counit]
  apply MorphismProperty.Over.Hom.ext
  refine Eq.trans ?_ ((smallEtaleBaseChangeComp_inv_app_left_fst j k (j ≫ k) rfl V).symm.trans ?_)
  · simp only [id_obj, Etale.comp_left, smallEtaleMapComp_hom_app_left, smallEtaleMap_map_left,
      smallEtaleMapBaseChangeAdj_counit_app_left]
    exact Category.id_comp _
  · simp
    rfl

/-- The comparison of restrictions along `j ≫ k` is conjugate to that of direct images. -/
private theorem conjugateEquiv_smallEtaleMapComp (j : X ⟶ Y) (k : Y ⟶ Z) [Etale j]
    [Etale k] :
    conjugateEquiv ((j ≫ k).smallEtaleMapBaseChangeAdj.sheafPushforwardContinuous
        (smallEtaleTopology X) (smallEtaleTopology Z))
      ((k.smallEtaleMapBaseChangeAdj.sheafPushforwardContinuous
        (smallEtaleTopology Y) (smallEtaleTopology Z)).comp
        (j.smallEtaleMapBaseChangeAdj.sheafPushforwardContinuous
          (smallEtaleTopology X) (smallEtaleTopology Y)))
      (sheafPushforwardContinuousComp' (smallEtaleMapComp j k).symm A (smallEtaleTopology X)
        (smallEtaleTopology Y) (smallEtaleTopology Z)).hom =
      (j.smallEtalePushforwardComp k A).hom := by
  ext F V
  rw [smallEtalePushforwardComp_hom_app_hom_app]
  have h := congrArg (fun f ↦ F.obj.map f.op) (unit_comp_map_mapComp_comp_counit j k V.unop)
  simp only [op_comp, Functor.map_comp, Category.assoc] at h
  refine Eq.trans ?_ h
  simp
  rfl

/-- The comparison of restriction along `𝟙 X` with `𝟭` is conjugate to that of direct images. -/
private theorem conjugateEquiv_smallEtaleMapId (X : Scheme.{u}) :
    conjugateEquiv .id ((𝟙 X : X ⟶ X).smallEtaleMapBaseChangeAdj.sheafPushforwardContinuous
        (smallEtaleTopology X) (smallEtaleTopology X))
      (sheafPushforwardContinuousId' (smallEtaleMapId X) A (smallEtaleTopology X)).hom =
      (smallEtalePushforwardId X A).inv := by
  ext F V
  have h : (smallEtaleMapId X).inv.app ((𝟙 X : X ⟶ X).smallEtaleBaseChange.obj V.unop) ≫
      (𝟙 X : X ⟶ X).smallEtaleMapBaseChangeAdj.counit.app V.unop =
        (smallEtaleBaseChangeId X).hom.app V.unop := by
    apply MorphismProperty.Over.Hom.ext
    simp only [id_obj, Etale.comp_left, smallEtaleMapId_inv_app_left,
      smallEtaleMapBaseChangeAdj_counit_app_left, smallEtaleBaseChangeId_hom_app_left]
    exact Category.id_comp _
  have h' := congrArg (fun f ↦ F.obj.map f.op) h
  simp only [op_comp, Functor.map_comp] at h'
  refine Eq.trans ?_ (h'.trans ?_)
  · simp
    rfl
  · simp

/-- The comparison `(𝟙 X)^* ≅ 𝟭` of inverse images is the identification of `(𝟙 X)^*` with
restriction along `(𝟙 X).smallEtaleMap`, followed by the comparison of the latter with `𝟭`. -/
theorem smallEtalePullbackId_hom_eq (X : Scheme.{u}) :
    (smallEtalePullbackId X A).hom =
      ((𝟙 X : X ⟶ X).smallEtalePullbackIsoMapPushforward A).hom ≫
        (sheafPushforwardContinuousId' (smallEtaleMapId X) A (smallEtaleTopology X)).hom := by
  apply (conjugateEquiv .id ((𝟙 X : X ⟶ X).smallEtaleAdjunction A)).injective
  rw [← conjugateEquiv_comp _ ((𝟙 X : X ⟶ X).smallEtaleMapBaseChangeAdj.sheafPushforwardContinuous
        (smallEtaleTopology X) (smallEtaleTopology X)),
    conjugateEquiv_smallEtalePullbackIsoMapPushforward_hom, conjugateEquiv_smallEtaleMapId,
    conjugateEquiv_sheafPullbackId'_hom]
  exact (Category.comp_id _).symm

/-- For étale `j` and `k`, the comparison `(j ≫ k)^* ≅ k^* ⋙ j^*` of inverse images becomes the
comparison of the restrictions along `smallEtaleMapComp j k`, once the three inverse images are
identified with restrictions. -/
@[reassoc]
theorem smallEtalePullbackComp_hom_comp_smallEtalePullbackIsoMapPushforward (j : X ⟶ Y)
    (k : Y ⟶ Z) [Etale j] [Etale k] :
    (j.smallEtalePullbackComp k A).hom ≫
        whiskerRight (k.smallEtalePullbackIsoMapPushforward A).hom (j.smallEtalePullback A) ≫
          whiskerLeft _ (j.smallEtalePullbackIsoMapPushforward A).hom ≫
            (sheafPushforwardContinuousComp' (smallEtaleMapComp j k).symm A (smallEtaleTopology X)
              (smallEtaleTopology Y) (smallEtaleTopology Z)).hom =
      ((j ≫ k).smallEtalePullbackIsoMapPushforward A).hom := by
  let rj := j.smallEtaleMapBaseChangeAdj.sheafPushforwardContinuous (E := A)
        (smallEtaleTopology X) (smallEtaleTopology Y)
  let rk := k.smallEtaleMapBaseChangeAdj.sheafPushforwardContinuous (E := A)
        (smallEtaleTopology Y) (smallEtaleTopology Z)
  let rjk := (j ≫ k).smallEtaleMapBaseChangeAdj.sheafPushforwardContinuous (E := A)
        (smallEtaleTopology X) (smallEtaleTopology Z)
  apply (conjugateEquiv rjk ((j ≫ k).smallEtaleAdjunction A)).injective
  rw [conjugateEquiv_smallEtalePullbackIsoMapPushforward_hom,
    ← conjugateEquiv_comp rjk ((k.smallEtaleAdjunction A).comp (j.smallEtaleAdjunction A)),
    ← conjugateEquiv_comp rjk (rk.comp (j.smallEtaleAdjunction A)),
    ← conjugateEquiv_comp rjk (rk.comp rj),
    conjugateEquiv_whiskerRight, conjugateEquiv_whiskerLeft,
    conjugateEquiv_smallEtalePullbackIsoMapPushforward_hom,
    conjugateEquiv_smallEtalePullbackIsoMapPushforward_hom, conjugateEquiv_smallEtaleMapComp,
    conjugateEquiv_smallEtalePullbackComp_hom]
  simp

end AlgebraicGeometry.Scheme.Hom
