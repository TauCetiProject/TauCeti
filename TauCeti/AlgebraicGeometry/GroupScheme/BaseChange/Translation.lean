/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation.BaseChange

/-!
# Base change of translations along a composite

Let `G` be a monoid object over a scheme `S`, for instance a group scheme, and let
`x : T ⟶ S` and `b : T' ⟶ T`. The base changes of `G` along `x` and along `b ≫ x` are related by
the comparison map `G ×_S T' ⟶ G ×_S T` over `b`, the inverse of the pasting isomorphism
`Limits.pullbackLeftPullbackSndIso` followed by the first projection. This file shows that the
comparison map intertwines left multiplication by a section over `T'` with left multiplication by
a section over `T` when the two sections have the same image in `G`.

## Main results

* `TauCeti.GroupScheme.mulLeft_left_comp_pullbackLeftPullbackSndIso_inv_fst`: compatibility of
  left multiplication by sections with the comparison map.

## References

* Adapted from `New.ThetaObject.IsPullbackAlong.translationLift_comm_coordSection` in
  `src/Lib/Shimura/ThetaModuli/ThetaFamilyRigidity.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`
  (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry

open scoped CategoryTheory.MonObj CategoryTheory.Obj

universe u

namespace TauCeti.GroupScheme

variable {S T T' : Scheme.{u}} (x : T ⟶ S) (b : T' ⟶ T) (G : Over S)

variable {x b G} in
/-- The comparison map `G ×_S T' ⟶ G ×_S T` intertwines left multiplication by a section `z'`
with left multiplication by a section `z` when `z'` is the pull-back of `z`. -/
theorem mulLeft_left_comp_pullbackLeftPullbackSndIso_inv_fst [MonObj G]
    {z : 𝟙_ (Over T) ⟶ (Over.pullback x).obj G} {z' : 𝟙_ (Over T') ⟶ (Over.pullback (b ≫ x)).obj G}
    (hz : z'.left ≫ Limits.pullback.fst G.hom (b ≫ x) = b ≫ z.left ≫ Limits.pullback.fst G.hom x) :
    (MonObj.mulLeft z').left ≫ (Limits.pullbackLeftPullbackSndIso G.hom x b).inv ≫
        Limits.pullback.fst _ _ =
      ((Limits.pullbackLeftPullbackSndIso G.hom x b).inv ≫ Limits.pullback.fst _ _) ≫
        (MonObj.mulLeft z).left := by
  set f := (Limits.pullbackLeftPullbackSndIso G.hom x b).inv ≫ Limits.pullback.fst _ _
  have hf₁ : f ≫ Limits.pullback.fst G.hom x = Limits.pullback.fst G.hom (b ≫ x) := by simp [f]
  have hf₂ : f ≫ Limits.pullback.snd G.hom x = Limits.pullback.snd G.hom (b ≫ x) ≫ b := by
    simp [f]
  let e := (Over.mapPullbackAdj x).homEquiv ((Over.pullback x).obj G) G
  let e' := (Over.mapPullbackAdj (b ≫ x)).homEquiv ((Over.pullback (b ≫ x)).obj G) G
  let gS : (Over.map (b ≫ x)).obj ((Over.pullback (b ≫ x)).obj G) ⟶
      (Over.map x).obj ((Over.pullback x).obj G) :=
    Over.homMk f (by simp [reassoc_of% hf₂])
  have h1 : gS ≫ e.symm (𝟙 _) = e'.symm (𝟙 _) := by
    ext
    simp [e, e', gS, Over.mapPullbackAdj_homEquiv_symm_left, hf₁]
  have h2 : gS ≫ e.symm (SemiCartesianMonoidalCategory.toUnit _ ≫ z) =
      e'.symm (SemiCartesianMonoidalCategory.toUnit _ ≫ z') := by
    ext
    simp [e, e', gS, Over.mapPullbackAdj_homEquiv_symm_left, hz,
      reassoc_of% hf₂]
  apply Limits.pullback.hom_ext
  · calc ((MonObj.mulLeft z').left ≫ f) ≫ Limits.pullback.fst G.hom x
      _ = (e'.symm ((SemiCartesianMonoidalCategory.toUnit _ ≫ z') * 𝟙 _)).left := by
        rw [Over.mapPullbackAdj_homEquiv_symm_left, MonObj.mulLeft_def, Category.assoc,
          hf₁]
      _ = (gS ≫ (e.symm (SemiCartesianMonoidalCategory.toUnit _ ≫ z) * e.symm (𝟙 _))).left := by
        rw [Over.mapPullbackAdj_homEquiv_symm_mul, MonObj.comp_mul, h1, h2]
      _ = (f ≫ (MonObj.mulLeft z).left) ≫ Limits.pullback.fst G.hom x := by
        rw [← Over.mapPullbackAdj_homEquiv_symm_mul, Over.comp_left,
          Over.mapPullbackAdj_homEquiv_symm_left, MonObj.mulLeft_def, Category.assoc]
        -- `gS` has underlying morphism `f` (`Over.homMk_left`)
        rfl
  · have h' : (MonObj.mulLeft z').left ≫ Limits.pullback.snd G.hom (b ≫ x) =
        Limits.pullback.snd G.hom (b ≫ x) := Over.w (MonObj.mulLeft z')
    have h : (MonObj.mulLeft z).left ≫ Limits.pullback.snd G.hom x =
        Limits.pullback.snd G.hom x := Over.w (MonObj.mulLeft z)
    simp only [Category.assoc, hf₂]
    rw [reassoc_of% h', h, hf₂]

end TauCeti.GroupScheme
