/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation
import TauCeti.CategoryTheory.Comma.Over.Pullback
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon

/-!
# Base change of translations

Let `C` be a category with pullbacks, `t : S' ⟶ S` a morphism of `C` and `G` a monoid object of
`Over S`, for instance a group scheme over `S`. The projection from the base change `G'` of `G`
along `t` to `G` intertwines the multiplication by a section `z'` of `G'` with the multiplication by
a section `z` of `G`, when `z'` and `z` have the same image in `G`.

## Main results

* `TauCeti.MonObj.mulLeft_left_comp_pullback_fst`: compatibility of left multiplication by
  sections with base change.
* `TauCeti.leftTranslation_hom_left_comp_pullback_fst`: the same for left translations of a group
  object.

## References

* Extracted from the proof of
  `New.ThetaObject.IsPullbackAlong.translationLift_comm_coordSection` in
  `src/Lib/Shimura/ThetaModuli/ThetaFamilyRigidity.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

open scoped CategoryTheory.MonObj CategoryTheory.Obj

attribute [local instance] Over.cartesianMonoidalCategory

namespace TauCeti

universe v u

variable {C : Type u} [Category.{v} C] [HasPullbacks C] {S S' : C} (t : S' ⟶ S) {G : Over S}

/-- Let `G` be a monoid object over `S` and `z`, `z'` sections of `G` and of its base change `G'`
along `t : S' ⟶ S` with the same image in `G`. The projection `G' ⟶ G` intertwines left
multiplication by `z'` with left multiplication by `z`. -/
@[reassoc]
theorem MonObj.mulLeft_left_comp_pullback_fst [MonObj G] {z : 𝟙_ (Over S) ⟶ G}
    {z' : 𝟙_ (Over S') ⟶ (Over.pullback t).obj G}
    (hz : z'.left ≫ pullback.fst G.hom t = t ≫ z.left) :
    (MonObj.mulLeft z').left ≫ pullback.fst G.hom t =
      pullback.fst G.hom t ≫ (MonObj.mulLeft z).left := by
  let e := (Over.mapPullbackAdj t).homEquiv ((Over.pullback t).obj G) G
  -- the projection `G' ⟶ G`, as a point of `G` over `S`
  have hid : (e.symm (𝟙 _)).left = pullback.fst G.hom t := by
    simp [e]
  -- the constant points `z'` and `z` agree in `G`
  have hconst : e.symm (toUnit _ ≫ z') = toUnit _ ≫ z := by
    ext
    simp only [e, Over.mapPullbackAdj_homEquiv_symm_left, Over.comp_left, Category.assoc, hz]
    simp
  calc (MonObj.mulLeft z').left ≫ pullback.fst G.hom t
    _ = (e.symm ((toUnit _ ≫ z') * 𝟙 _)).left := by
      rw [Over.mapPullbackAdj_homEquiv_symm_left, MonObj.mulLeft_def]
    _ = (e.symm (𝟙 _) ≫ MonObj.mulLeft z).left := by
      rw [Adjunction.homMulEquiv_symm_mul, hconst, MonObj.comp_mulLeft]
    _ = pullback.fst G.hom t ≫ (MonObj.mulLeft z).left := by
      rw [Over.comp_left, hid]

/-- Let `G` be a group object over `S`, for instance a group scheme, and `z`, `z'` sections of `G`
and of its base change `G'` along `t : S' ⟶ S` with the same image in `G`. The projection `G' ⟶ G`
intertwines the translation by `z'` with the translation by `z`. -/
@[reassoc]
theorem leftTranslation_hom_left_comp_pullback_fst [GrpObj G] {z : 𝟙_ (Over S) ⟶ G}
    {z' : 𝟙_ (Over S') ⟶ (Over.pullback t).obj G}
    (hz : z'.left ≫ pullback.fst G.hom t = t ≫ z.left) :
    (leftTranslation z').hom.left ≫ pullback.fst G.hom t =
      pullback.fst G.hom t ≫ (leftTranslation z).hom.left := by
  simpa only [leftTranslation_hom] using MonObj.mulLeft_left_comp_pullback_fst t hz

end TauCeti
