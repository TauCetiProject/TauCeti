/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.OverMap.Composition
public import TauCeti.CategoryTheory.Comma.Over.Pullback

/-!
# Base change for extension by zero on slice sites

A pullback square identifies two composites of functors on slices. The induced
comparison of module sheaves respects the coefficient maps by the first projection
identity. Taking its mate gives base change for left adjoints to restriction.
The mate of this base change is the square of restrictions `overMapRestrictionSquare`
(`overMapExtensionByZeroIso_mate`), for any two left adjoints to restriction.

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

/-- The square of restrictions obtained from the inverse comparison of direct images by taking
its mate under the adjunctions between restriction and direct image. -/
noncomputable def overMapRestrictionSquare (sq : IsPullback fst snd f g) :
    TwoSquare (overMap.{v} R f) (overMap R g) (overMap R fst) (overMap R snd) :=
  (mateEquiv (overMapPushforwardAdj R g) (overMapPushforwardAdj R fst)).symm
    (overMapOverPullbackIso R sq).inv

/-- The restriction square as the inverse mate of the comparison of direct images. -/
theorem overMapRestrictionSquare_def (sq : IsPullback fst snd f g) :
    overMapRestrictionSquare.{u, v} R sq =
      (mateEquiv (overMapPushforwardAdj R g) (overMapPushforwardAdj R fst)).symm
        (overMapOverPullbackIso R sq).inv :=
  (rfl)

/-- The mate of base change for extension by zero is the restriction square. -/
theorem overMapExtensionByZeroIso_mate (sq : IsPullback fst snd f g) :
    mateEquiv a b (overMapExtensionByZeroIso R a b sq).hom = overMapRestrictionSquare R sq := by
  apply (mateEquiv a b).eq_symm_apply.mp
  rw [overMapRestrictionSquare, iterated_mateEquiv_conjugateEquiv_symm]
  apply NatTrans.ext
  funext M
  let d := (overMapPushforwardAdj R fst).comp b
  apply (d.homEquiv M ((L ⋙ overMap R g).obj M)).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  exact (overMapExtensionByZeroIso_unit R a b sq M).symm.trans
    (unit_conjugateEquiv_symm (a.comp (overMapPushforwardAdj R g)) d
      (overMapOverPullbackIso R sq).inv M)

end CategoryTheory.Sheaf
