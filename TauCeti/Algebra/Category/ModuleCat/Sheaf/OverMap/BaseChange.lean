/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.OverMap.Composition
import TauCeti.CategoryTheory.Adjunction.Mates
public import TauCeti.CategoryTheory.Comma.Over.Pullback

/-!
# Base change for extension by zero on slice sites

A pullback square identifies two composites of functors on slices. The induced
comparison of module sheaves respects the coefficient maps by the first projection
identity. Taking its mate gives base change for left adjoints to restriction.
The mate of this base change is the comparison `overMapRestrictionSquareIso` of the
composite restrictions (`overMapExtensionByZeroIso_mate`), for any two left adjoints to restriction.

## References

* P. Scholze, *Étale cohomology of diamonds*, Definition/Proposition 19.1, pp. 107–108.
* `CategoryTheory.IsPullback.overPullbackCompMapIso` in Tau Ceti.
* `SheafOfModules.pushforwardComp`, `SheafOfModules.pushforwardCongr₂` and
  `CategoryTheory.conjugateIsoEquiv` in Mathlib.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.Sheaf

open SheafOfModules

universe u v u₁ v₁

variable {C : Type u₁} [Category.{v₁} C] [HasPullbacks C] {J : GrothendieckTopology C}
  (R : Sheaf J RingCat.{u}) {P X Y Z : C}
  {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

/-- Restriction along `snd` followed by direct image along `fst` agrees with
direct image along `g` followed by restriction along `f`. -/
noncomputable def overMapOverPullbackIso (sq : IsPullback fst snd f g) :
    overMap.{v} R snd ⋙ overPullback R fst ≅ overPullback R g ⋙ overMap R f := by
  have := Functor.isContinuous_comp (Over.pullback fst) (Over.map snd)
    (J.over X) (J.over P) (J.over Y)
  have := Functor.isContinuous_comp (Over.map f) (Over.pullback g)
    (J.over X) (J.over Z) (J.over Y)
  refine pushforwardComp _ _ ≪≫ (pushforwardCongr₂ _ sq.overPullbackCompMapIso ?_).symm ≪≫
    (pushforwardComp _ _).symm
  ext : 2
  funext U
  -- pushforwardCompHom composes the coefficient maps. The identity maps on the two
  -- restrictions reduce to identities only after unfolding pushforwardOverMapIso and
  -- the composite sheaf pushforward, so we expose both composites before rewriting.
  change 𝟙 _ ≫ R.obj.map (pullback.fst (U.unop.hom ≫ f) g).op ≫
    R.obj.map (sq.overPullbackCompMapIso.hom.app U.unop).left.op =
      R.obj.map (pullback.fst U.unop.hom fst).op ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id, ← Functor.map_comp, ← op_comp,
    sq.overPullbackCompMapIso_hom_app_left_fst]

/-- The hom of the base change comparison on sections. -/
@[simp]
lemma overMapOverPullbackIso_hom_app_val_app (sq : IsPullback fst snd f g)
    (M : SheafOfModules.{v} (R.over Y)) (U : (Over X)ᵒᵖ)
    (x : M.val.obj (Opposite.op ((Over.pullback fst ⋙ Over.map snd).obj U.unop))) :
    dsimp% ((overMapOverPullbackIso R sq).hom.app M).val.app U x =
      M.val.map (sq.overPullbackCompMapIso.inv.app U.unop).op x := by rfl

/-- The inverse of the base change comparison on sections. -/
@[simp]
lemma overMapOverPullbackIso_inv_app_val_app (sq : IsPullback fst snd f g)
    (M : SheafOfModules.{v} (R.over Y)) (U : (Over X)ᵒᵖ)
    (x : M.val.obj (Opposite.op ((Over.map f ⋙ Over.pullback g).obj U.unop))) :
    dsimp% ((overMapOverPullbackIso R sq).inv.app M).val.app U x =
      M.val.map (sq.overPullbackCompMapIso.hom.app U.unop).op x := by rfl

variable {L : SheafOfModules.{v} (R.over X) ⥤ SheafOfModules.{v} (R.over Z)}
  {L' : SheafOfModules.{v} (R.over P) ⥤ SheafOfModules.{v} (R.over Y)}
  (a : L ⊣ overMap R f) (b : L' ⊣ overMap R snd)

/-- Base change for extension by zero along a pullback square, given by the mate
of the comparison of the right adjoints. -/
noncomputable def overMapExtensionByZeroIso (sq : IsPullback fst snd f g) :
    overMap R fst ⋙ L' ≅ L ⋙ overMap R g :=
  (conjugateIsoEquiv (a.comp (overMapPushforwardAdj R g))
    ((overMapPushforwardAdj R fst).comp b)).symm (overMapOverPullbackIso R sq).symm

/-- The base change map transposes to the unit of the target composite followed
by the inverse comparison of the right adjoints. -/
theorem overMapExtensionByZeroIso_unit (sq : IsPullback fst snd f g)
    (M : SheafOfModules.{v} (R.over X)) :
    (a.comp (overMapPushforwardAdj R g)).unit.app M ≫
      (overMapOverPullbackIso R sq).inv.app ((L ⋙ overMap R g).obj M) =
    ((overMapPushforwardAdj R fst).comp b).unit.app M ≫
      (overMap R snd ⋙ overPullback R fst).map
        ((overMapExtensionByZeroIso R a b sq).hom.app M) :=
  unit_conjugateEquiv_symm (a.comp (overMapPushforwardAdj R g))
    ((overMapPushforwardAdj R fst).comp b) (overMapOverPullbackIso R sq).inv M

omit [HasPullbacks C] in
/-- On sections, transport of restriction along an equality of morphisms is the presheaf
restriction map of the induced comparison of slice functors. -/
private theorem eqToHom_overMap_app_val_app {k k' : P ⟶ Z} (e : k = k')
    (M : SheafOfModules.{v} (R.over Z)) (U : (Over P)ᵒᵖ)
    (x : M.val.obj (Opposite.op ((Over.map k).obj U.unop))) :
    ((eqToHom (congrArg (overMap.{v} R) e)).app M).val.app U x =
      M.val.presheaf.map ((Over.mapCongr k' k e.symm).hom.app U.unop).op x := by
  subst e
  exact (ConcreteCategory.congr_hom (M.val.presheaf.map_id _) x).symm

omit [HasPullbacks C] in
/-- On sections, the restriction square is the presheaf restriction map of the comparison of
the two composite slice functors. -/
private theorem overMapRestrictionSquareIso_hom_app_val_app (w : fst ≫ f = snd ≫ g)
    (M : SheafOfModules.{v} (R.over Z)) (U : (Over P)ᵒᵖ)
    (x : M.val.obj (Opposite.op ((Over.map fst ⋙ Over.map f).obj U.unop))) :
    ((overMapRestrictionSquareIso.{u, v} R w).hom.app M).val.app U x =
      M.val.presheaf.map ((Over.mapComp snd g).inv.app U.unop ≫
        (Over.mapCongr (snd ≫ g) (fst ≫ f) w.symm).hom.app U.unop ≫
        (Over.mapComp fst f).hom.app U.unop).op x := by
  rw [overMapRestrictionSquareIso_def, op_comp, op_comp, Functor.map_comp, Functor.map_comp]
  refine (overMapCompIso_inv_app_val_app R snd g M U _).trans (congrArg _ ?_)
  refine (eqToHom_overMap_app_val_app R w M U _).trans (congrArg _ ?_)
  exact overMapCompIso_hom_app_val_app R fst f M U x

/-- The comparison of pullback functors on slices is compatible with the counits of the
adjunctions between composition and pullback. -/
private theorem map_overPullbackCompMapIso_hom_app_comp_counit (sq : IsPullback fst snd f g)
    (U : Over X) :
    (Over.map g).map (sq.overPullbackCompMapIso.hom.app U) ≫
        (Over.mapPullbackAdj g).counit.app ((Over.map f).obj U) =
      ((Over.mapComp snd g).inv.app ((Over.pullback fst).obj U) ≫
        (Over.mapCongr (snd ≫ g) (fst ≫ f) sq.w.symm).hom.app ((Over.pullback fst).obj U) ≫
        (Over.mapComp fst f).hom.app ((Over.pullback fst).obj U)) ≫
        (Over.map f).map ((Over.mapPullbackAdj fst).counit.app U) := by
  apply Over.OverMorphism.ext
  simp [sq.overPullbackCompMapIso_hom_app_left_fst]

/-- An equality of composites gives an equality of iterated presheaf restriction maps. -/
private theorem presheaf_map_map_eq {D : Type*} [Category* D] (F : Dᵒᵖ ⥤ Ab) {A B B' E : D}
    {a : A ⟶ B} {b : B ⟶ E} {c : A ⟶ B'} {d : B' ⟶ E} (h : a ≫ b = c ≫ d)
    (x : F.obj (Opposite.op E)) :
    F.map a.op (F.map b.op x) = F.map c.op (F.map d.op x) := by
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← F.map_comp, ← F.map_comp,
    ← op_comp, ← op_comp, h]

/-- The mate, under the adjunctions between restriction and direct image, of the restriction
square of a pullback square is the inverse of the comparison of direct images. -/
theorem mateEquiv_overMapRestrictionSquareIso_hom (sq : IsPullback fst snd f g) :
    mateEquiv (overMapPushforwardAdj R g) (overMapPushforwardAdj R fst)
        (overMapRestrictionSquareIso.{u, v} R sq.w).hom =
      (overMapOverPullbackIso R sq).inv := by
  refine (Adjunction.mateEquiv_eq_iff_unit _ _ _ _).mpr fun M ↦ ?_
  apply SheafOfModules.hom_ext
  ext U x
  refine (overMapOverPullbackIso_inv_app_val_app R sq ((overMap R g).obj M) U _).trans ?_
  refine Eq.trans ?_ (overMapRestrictionSquareIso_hom_app_val_app R sq.w M
    (Opposite.op ((Over.pullback fst).obj U.unop)) _).symm
  exact presheaf_map_map_eq M.val.presheaf
    (map_overPullbackCompMapIso_hom_app_comp_counit sq U.unop) x

/-- The mate of base change for extension by zero is the restriction square. -/
theorem overMapExtensionByZeroIso_mate (sq : IsPullback fst snd f g) :
    mateEquiv a b (overMapExtensionByZeroIso R a b sq).hom =
      (overMapRestrictionSquareIso R sq.w).hom := by
  apply (mateEquiv a b).eq_symm_apply.mp
  rw [(mateEquiv _ _).eq_symm_apply.mpr (mateEquiv_overMapRestrictionSquareIso_hom R sq),
    iterated_mateEquiv_conjugateEquiv_symm]
  rfl

end CategoryTheory.Sheaf
