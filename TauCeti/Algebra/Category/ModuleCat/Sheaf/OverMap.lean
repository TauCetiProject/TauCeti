/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
import Mathlib.CategoryTheory.Adjunction.Triple
import TauCeti.CategoryTheory.Comma.Over.Pullback

/-!
# Extension by zero along a monomorphism of slice objects

For a monomorphism `i : X ⟶ Y`, restriction along `Over.map i` has a right adjoint
given by pushforward along `Over.pullback i`. Its counit acts on sections by the
unit of the slice adjunction, which is invertible. Thus the left adjoint of
restriction, when it exists, has invertible unit and is fully faithful.

## References

* P. Scholze, *Étale cohomology of diamonds*, Remark 19.3, p. 108.
* `SheafOfModules.pushforwardPushforwardAdj` and `CategoryTheory.Adjunction.Triple`
  in Mathlib, and `CategoryTheory.Over.isIso_mapPullbackAdj_unit_app` in Tau Ceti.
* `SheafOfModules.pushforwardNatIso` in Mathlib.
-/

public section

open CategoryTheory Limits

namespace SheafOfModules

universe u v u₁ v₁

variable {C : Type u₁} [Category.{v₁} C] [HasPullbacks C] {J : GrothendieckTopology C}
  (R : Sheaf J RingCat.{u}) {X Y : C} (i : X ⟶ Y) [Mono i]

/-- Restricting after extension by zero along a monomorphism recovers the original
module sheaf via the canonical unit of the pullback-pushforward adjunction. -/
instance isIso_pullbackPushforwardAdjunction_unit_overMap
    [(pushforward.{v} (F := Over.map i) (Sheaf.pushforwardOverMapIso R i).inv).IsRightAdjoint] :
    IsIso (pullbackPushforwardAdjunction.{v} (F := Over.map i)
      (Sheaf.pushforwardOverMapIso R i).inv).unit := by
  let t : Adjunction.Triple _ (overMap.{v} R i) _ :=
    ⟨pullbackPushforwardAdjunction (F := Over.map i) (Sheaf.pushforwardOverMapIso R i).inv,
      overMapPushforwardAdj R i⟩
  apply t.isIso_unit_iff_isIso_counit.mpr
  have : IsIso (Over.mapPullbackAdj i).unit :=
    (NatTrans.isIso_iff_isIso_app _).mpr fun _ ↦ inferInstance
  dsimp only [t, overMapPushforwardAdj, pushforwardPushforwardAdj]
  have := Functor.isContinuous_comp (Over.map i) (Over.pullback i)
    (J.over X) (J.over Y) (J.over X)
  refine IsIso.comp_isIso' (pushforwardComp _ _).isIso_hom (IsIso.comp_isIso' ?_ inferInstance)
  exact (pushforwardNatIso _ (asIso (Over.mapPullbackAdj i).unit)).isIso_hom

end SheafOfModules
