/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Comma.Over.Pullback
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map

/-!
# Base change along identities and composites, with the new base as the first factor

For `X : Over S` and `g : S' ⟶ S`, the base change of `X` along `g` with the new base as the first
factor is the object `Over.mk (pullback.fst g X.hom)` of `Over S'`. Its functoriality in `X` is
`CategoryTheory.Over.pullbackLeftHom`. This file identifies it when `g` is an identity or a
composite. These are the analogues of Mathlib's `Over.pullbackId` and `Over.pullbackComp`, which
concern the functor `Over.pullback g`, where the new base is the second factor. Both identifications
are natural in `X`.

## Main definitions

* `CategoryTheory.Over.pullbackLeftIdIso`: the isomorphism `S ×_S X ≅ X` over `S`.
* `CategoryTheory.Over.pullbackLeftCompIso`: the isomorphism `S'' ×_{S'} (S' ×_S X) ≅ S'' ×_S X`
  over `S''`.

## Main results

* `CategoryTheory.Over.pullbackLeftHom_comp_pullbackLeftIdIso_hom`,
  `CategoryTheory.Over.pullbackLeftHom_comp_pullbackLeftCompIso_hom`: their naturality in `X`.
-/

public section

open CategoryTheory.Limits

universe v u

namespace CategoryTheory.Over

noncomputable section

variable {C : Type u} [Category.{v} C] {S S' S'' : C} (X : Over S)

section Id

variable [HasPullback (𝟙 S) X.hom]

/-- The base change of an object `X` over `S` along `𝟙 S` is `X`: the projection `S ×_S X ⟶ X` is an
isomorphism over `S`. -/
def pullbackLeftIdIso : Over.mk (pullback.fst (𝟙 S) X.hom) ≅ X :=
  Over.isoMk (asIso (pullback.snd (𝟙 S) X.hom)) (by simp [← pullback.condition])

/-- The identification `S ×_S X ≅ X` is the second projection. -/
@[simp]
theorem pullbackLeftIdIso_hom_left :
    (pullbackLeftIdIso X).hom.left = pullback.snd (𝟙 S) X.hom :=
  (rfl)

/-- The inverse of the identification `S ×_S X ≅ X` is the inverse of the second projection. -/
@[simp]
theorem pullbackLeftIdIso_inv_left :
    (pullbackLeftIdIso X).inv.left = inv (pullback.snd (𝟙 S) X.hom) :=
  (rfl)

/-- The identification `S ×_S X ≅ X` is natural in `X`. -/
@[reassoc]
theorem pullbackLeftHom_comp_pullbackLeftIdIso_hom {X Y : Over S} [HasPullback (𝟙 S) X.hom]
    [HasPullback (𝟙 S) Y.hom] (f : X ⟶ Y) :
    pullbackLeftHom (𝟙 S) f ≫ (pullbackLeftIdIso Y).hom = (pullbackLeftIdIso X).hom ≫ f := by
  ext1
  simp

end Id

section Comp

variable (g : S' ⟶ S) (t : S'' ⟶ S') [HasPullback g X.hom]
  [HasPullback t (Over.mk (pullback.fst g X.hom)).hom] [HasPullback (t ≫ g) X.hom]

/-- For an object `X` over `S` and morphisms `t : S'' ⟶ S'` and `g : S' ⟶ S`, the iterated base
change `S'' ×_{S'} (S' ×_S X)` is isomorphic over `S''` to the base change `S'' ×_S X` along the
composite. -/
def pullbackLeftCompIso :
    Over.mk (pullback.fst t (Over.mk (pullback.fst g X.hom)).hom) ≅
      Over.mk (pullback.fst (t ≫ g) X.hom) :=
  -- Instance search does not see that `(Over.mk p).hom` is `p`, here and in the lemmas below.
  haveI : HasPullback t (pullback.fst g X.hom) := ‹HasPullback t (Over.mk _).hom›
  Over.isoMk (pullbackRightPullbackFstIso g X.hom t) (by simp)

/-- The underlying morphism of `pullbackLeftCompIso` is the pasting isomorphism of pullbacks. -/
@[simp]
theorem pullbackLeftCompIso_hom_left :
    haveI : HasPullback t (pullback.fst g X.hom) := ‹HasPullback t (Over.mk _).hom›
    (pullbackLeftCompIso X g t).hom.left = (pullbackRightPullbackFstIso g X.hom t).hom :=
  (rfl)

/-- The underlying morphism of the inverse of `pullbackLeftCompIso` is the inverse of the pasting
isomorphism of pullbacks. -/
@[simp]
theorem pullbackLeftCompIso_inv_left :
    haveI : HasPullback t (pullback.fst g X.hom) := ‹HasPullback t (Over.mk _).hom›
    (pullbackLeftCompIso X g t).inv.left = (pullbackRightPullbackFstIso g X.hom t).inv :=
  (rfl)

/-- The identification `S'' ×_{S'} (S' ×_S X) ≅ S'' ×_S X` is natural in `X`. -/
@[reassoc]
theorem pullbackLeftHom_comp_pullbackLeftCompIso_hom {X Y : Over S} (f : X ⟶ Y)
    [HasPullback g X.hom] [HasPullback g Y.hom]
    [HasPullback t (Over.mk (pullback.fst g X.hom)).hom]
    [HasPullback t (Over.mk (pullback.fst g Y.hom)).hom]
    [HasPullback (t ≫ g) X.hom] [HasPullback (t ≫ g) Y.hom] :
    pullbackLeftHom t (pullbackLeftHom g f) ≫ (pullbackLeftCompIso Y g t).hom =
      (pullbackLeftCompIso X g t).hom ≫ pullbackLeftHom (t ≫ g) f := by
  have : HasPullback t (pullback.fst g X.hom) := ‹HasPullback t (Over.mk _).hom›
  have : HasPullback t (pullback.fst g Y.hom) := ‹HasPullback t (Over.mk _).hom›
  ext1
  simpa [pullbackLeftMap_def] using
    pullbackRightPullbackFstIso_hom_naturality X.hom Y.hom g t f.left f.w

end Comp

end

end CategoryTheory.Over
