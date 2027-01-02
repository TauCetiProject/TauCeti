/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Over
public import TauCeti.CategoryTheory.Comma.Over
public import TauCeti.CategoryTheory.Comma.Over.FiberProduct

/-!
# Restriction along a morphism of bases and comparison of topologies

Let `J` and `K` be Grothendieck topologies on `C` such that `K`-sheaves on the slices `Over X` are
`J`-sheaves, for instance a finer and a coarser topology on schemes. Every `K`-sheaf on `Over Y`
can be regarded as a `J`-sheaf, through the pushforward along the identity functor of `Over Y`.
This file shows that this comparison commutes with the restriction
`CategoryTheory.GrothendieckTopology.overMapPullback` of sheaves along a morphism `f : X ⟶ Y`.

For instance, a sheaf on the big fpqc site of a scheme `S`, regarded as an étale sheaf and then
restricted to the big étale site of a scheme `T` over `S`, is the restriction of the fpqc sheaf
to the big fpqc site of `T`, regarded as an étale sheaf.

When the category has pullbacks, a covering family in `Over Y` remains covering
after base change along `f : X ⟶ Y`. The functor `T ↦ T ×_S X` from `Over S` to `C` also preserves
covers.

The pushforward of sheaves along `Over.pullback f` is the direct image along `f`. It commutes with
restriction along every base change.

## Main declarations

* `CategoryTheory.GrothendieckTopology.sheafPushforwardContinuousIdCompOverMapPullbackIso`: the
  comparison of `K`-sheaves with `J`-sheaves commutes with `overMapPullback`.
* `CategoryTheory.Over.ofArrows_pullback_map_mem`: pullback in the slice preserves covering
  families.
* `CategoryTheory.GrothendieckTopology.coverPreserving_fiberProduct_obj`: the fibre product with a
  fixed object over `S` preserves covers.
* `CategoryTheory.GrothendieckTopology.overPushforwardBaseChangeIso`: direct images along morphisms
  of bases commute with restriction along every base change.
-/

public section

open CategoryTheory

namespace CategoryTheory.GrothendieckTopology

open Limits in
/-- Restriction along a map of slices is left adjoint to pushforward along base change. -/
instance (priority := 100) isLeftAdjoint_overMapPullback {C : Type*} [Category* C]
    (J : GrothendieckTopology C) (A : Type*) [Category* A] {X Y : C} (f : X ⟶ Y)
    [HasPullbacksAlong f] : (J.overMapPullback A f).IsLeftAdjoint := by
  let : (Over.pullback f).IsContinuous (J.over Y) (J.over X) :=
    (Over.mapPullbackAdj f).isContinuous_of_isCocontinuous (J.over X) (J.over Y)
  exact ((Over.mapPullbackAdj f).sheafPushforwardContinuous (E := A)
    (J.over X) (J.over Y)).isLeftAdjoint

variable {C : Type*} [Category* C] (J K : GrothendieckTopology C) (A : Type*) [Category* A]
  {X Y : C} (f : X ⟶ Y) [(𝟭 (Over X)).IsContinuous (J.over X) (K.over X)]
  [(𝟭 (Over Y)).IsContinuous (J.over Y) (K.over Y)]

/-- Regarding `K`-sheaves on `Over Y` as `J`-sheaves commutes with the restriction of sheaves
along `f : X ⟶ Y`: both composites send a `K`-sheaf `F` on `Over Y` to the presheaf
`U ↦ F (U ⟶ X ⟶ Y)` on `Over X`. -/
noncomputable def sheafPushforwardContinuousIdCompOverMapPullbackIso :
    (𝟭 (Over Y)).sheafPushforwardContinuous A (J.over Y) (K.over Y) ⋙ J.overMapPullback A f ≅
      K.overMapPullback A f ⋙ (𝟭 (Over X)).sheafPushforwardContinuous A (J.over X) (K.over X) :=
  -- Both composites are the pushforward along `Over.map f`, by definition.
  Iso.refl _

@[simp]
lemma sheafPushforwardContinuousIdCompOverMapPullbackIso_hom_app
    (F : Sheaf (K.over Y) A) :
    (sheafPushforwardContinuousIdCompOverMapPullbackIso J K A f).hom.app F = 𝟙 _ :=
  (rfl)

@[simp]
lemma sheafPushforwardContinuousIdCompOverMapPullbackIso_inv_app
    (F : Sheaf (K.over Y) A) :
    (sheafPushforwardContinuousIdCompOverMapPullbackIso J K A f).inv.app F = 𝟙 _ :=
  (rfl)

end CategoryTheory.GrothendieckTopology

namespace CategoryTheory.Over

open Limits

/-- A covering family over an object of a slice remains covering on the base change. -/
theorem ofArrows_pullback_map_mem {C : Type*} [Category* C] (J : GrothendieckTopology C)
    {X S : C} (f : X ⟶ S) [HasPullbacksAlong f]
    {T : Over S} {ι : Type*} {U : ι → Over S} (g : ∀ i, U i ⟶ T)
    (h : Sieve.ofArrows (fun i ↦ (U i).left) (fun i ↦ (g i).left) ∈ J T.left) :
    Sieve.ofArrows (fun i ↦ Limits.pullback (U i).hom f)
      (fun i ↦ ((Over.pullback f).map (g i)).left) ∈ J (Limits.pullback T.hom f) := by
  have comparison := Sieve.ofArrows_eq_pullback_of_isPullback (fun i ↦ (g i).left)
    (fun i ↦ Over.isPullback_pullback_map_left f (g i))
  exact comparison ▸ J.pullback_stable (Limits.pullback.fst T.hom f) h

end CategoryTheory.Over

namespace CategoryTheory.GrothendieckTopology

open Limits

/-- The fibre product `T ↦ T ×_S X` with a fixed object `X` over `S`, as a functor `Over S ⥤ C`,
preserves covers. -/
lemma coverPreserving_fiberProduct_obj {C : Type*} [Category* C] [HasPullbacks C]
    (J : GrothendieckTopology C) {S : C} (X : Over S) :
    CoverPreserving (J.over S) J ((Over.fiberProduct S).obj X) := by
  rw [Over.fiberProduct_obj]
  exact .comp _ _ (J.coverPreserving_overPullback X.hom) (J.over_forget_coverPreserving X.left)

section BaseChange

variable {C : Type*} [Category* C] [HasPullbacks C] (J : GrothendieckTopology C) (A : Type*)
  [Category* A] {X Y X' Y' : C} {f : Y ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y} {g : X' ⟶ X}

/-- **Base change for direct images on slice sites.** For a cartesian square with sides
`f : Y ⟶ X` and `g : X' ⟶ X`, the restriction to `X'` of the direct image along `f` is the direct
image along the base change `f' : Y' ⟶ X'` of the restriction to `Y'`. The direct image along `f` is
the pushforward along `Over.pullback f`, sending a sheaf `F` to `T ↦ F(T ×_X Y)`. -/
noncomputable def overPushforwardBaseChangeIso (sq : IsPullback f' g' g f) :
    (Over.pullback f).sheafPushforwardContinuous A (J.over X) (J.over Y) ⋙ J.overMapPullback A g ≅
      J.overMapPullback A g' ⋙
        (Over.pullback f').sheafPushforwardContinuous A (J.over X') (J.over Y') :=
  letI := Functor.isContinuous_comp (Over.pullback f') (Over.map g') (J.over X') (J.over Y')
    (J.over Y)
  letI := Functor.isContinuous_comp (Over.map g) (Over.pullback f) (J.over X') (J.over X)
    (J.over Y)
  -- Both composites of pushforwards are the pushforwards along the composite functors, by
  -- definition (`Functor.sheafPushforwardContinuousComp`).
  Functor.sheafPushforwardContinuousIso sq.overPullbackCompMapIso.symm A (J.over X') (J.over Y)

/-- Over `T`, the base change isomorphism restricts the sections of `F` along the identification
`T ×_X' Y' ≅ T ×_X Y` of objects over `Y`. -/
@[simp]
theorem overPushforwardBaseChangeIso_hom_app_hom_app (sq : IsPullback f' g' g f)
    (F : Sheaf (J.over Y) A) (T : (Over X')ᵒᵖ) :
    ((J.overPushforwardBaseChangeIso A sq).hom.app F).hom.app T =
      F.obj.map (sq.overPullbackCompMapIso.hom.app T.unop).op :=
  (rfl)

/-- Over `T`, the inverse of the base change isomorphism restricts the sections of `F` along the
identification `T ×_X Y ≅ T ×_X' Y'` of objects over `Y`. -/
@[simp]
theorem overPushforwardBaseChangeIso_inv_app_hom_app (sq : IsPullback f' g' g f)
    (F : Sheaf (J.over Y) A) (T : (Over X')ᵒᵖ) :
    ((J.overPushforwardBaseChangeIso A sq).inv.app F).hom.app T =
      F.obj.map (sq.overPullbackCompMapIso.inv.app T.unop).op :=
  (rfl)

end BaseChange

end CategoryTheory.GrothendieckTopology
