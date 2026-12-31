/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import TauCeti.CategoryTheory.Comma.Over.UnitPullback
import TauCeti.CategoryTheory.Comma.Over.Pullback

/-!
# The relative unit on a slice

For a natural transformation `η : 𝟭 C ⟶ L` to an endofunctor, the relative construction
over `Y` applies `L` and pulls back along `η.app Y`. This gives the unit used to extend
maps over the base in relative compactification.

* `CategoryTheory.Over.relativeUnit` gives the natural unit when pullbacks along
  `η.app Y` exist. Under this assumption, `CategoryTheory.Over.isIso_relativeUnit_app_iff`
  characterizes its invertible components by cartesian naturality squares.
* If `L` preserves the pullback for `X`, inverts the unit at `X.left` and `Y`, and
  `L η = η L` at `X.left`, then `CategoryTheory.Over.isIso_relativeUnit_app_obj_of_preservesLimit`
  gives invertibility at the image of `X`. Without requiring invertibility at `X.left`,
  `CategoryTheory.Over.map_relativeUnit_app_of_preservesLimit` identifies that component
  with the image of the component at `X`.

## References

* Peter Scholze, *Étale cohomology of diamonds*, Proposition 18.6 and Corollary 18.8,
  pp. 103–106, for the application to relative compactification.
* `CategoryTheory.Over.postMap` and `CategoryTheory.Over.mapPullbackAdj` for the
  construction, and `CategoryTheory.Over.isPullback_unit_of_preservesLimit` for
  cartesianity at the image.
* AI assistance: OpenAI Codex.
-/

public section

namespace CategoryTheory.Over

open Limits

variable {C : Type*} [Category* C] {L : C ⥤ C} {Y : C}
  (η : 𝟭 C ⟶ L) [HasPullbacksAlong (η.app Y)]

/-- When pullbacks along `η.app Y` exist, the relative unit is the transpose of
`postMap η` under the base change adjunction. -/
noncomputable def relativeUnit : 𝟭 (Over Y) ⟶ post L ⋙ pullback (η.app Y) where
  app X := (mapPullbackAdj (η.app Y)).homEquiv X ((post L).obj X) ((postMap η).app X)
  naturality {X Z} f :=
    (mapPullbackAdj (η.app Y)).homEquiv_naturality_left_square f
      ((postMap η).app Z) ((postMap η).app X) ((post L).map f) ((postMap η).naturality f)

/-- When pullbacks along `η.app Y` exist, the component is the adjoint transpose
of the map induced by `η`. -/
theorem relativeUnit_app (X : Over Y) :
    (relativeUnit η).app X =
      (mapPullbackAdj (η.app Y)).homEquiv X ((post L).obj X) ((postMap η).app X) :=
  (rfl)

/-- When pullbacks along `η.app Y` exist, the first projection of the relative unit
is the original unit at the source. -/
@[reassoc (attr := simp)]
theorem relativeUnit_app_left_fst (X : Over Y) :
    ((relativeUnit η).app X).left ≫ pullback.fst (L.map X.hom) (η.app Y) = η.app X.left := by
  rw [relativeUnit_app]
  exact mapPullbackAdj_homEquiv_left_fst (η.app Y) ((postMap η).app X)

/-- When pullbacks along `η.app Y` exist, the second projection of the relative unit
is the structure map. -/
@[reassoc (attr := simp)]
theorem relativeUnit_app_left_snd (X : Over Y) :
    ((relativeUnit η).app X).left ≫ pullback.snd (L.map X.hom) (η.app Y) = X.hom :=
  w ((relativeUnit η).app X)

/-- When pullbacks along `η.app Y` exist, the relative unit at `X` is invertible
exactly when the naturality square at its structure map is cartesian. -/
theorem isIso_relativeUnit_app_iff (X : Over Y) :
    IsIso ((relativeUnit η).app X) ↔ IsPullback (η.app X.left) X.hom (L.map X.hom) (η.app Y) := by
  rw [relativeUnit_app]
  exact isIso_mapPullbackAdj_homEquiv_iff (η.app Y) ((postMap η).app X)

variable (X : Over Y) [PreservesLimit (cospan (L.map X.hom) (η.app Y)) L]
  [IsIso (L.map (η.app X.left))] [IsIso (L.map (η.app Y))]

/-- If pullbacks along `η.app Y` exist, `L` preserves the pullback for `X`, inverts the unit
at `X.left` and `Y`, and `L η = η L` at `X.left`, the relative unit at the image is invertible. -/
theorem isIso_relativeUnit_app_obj_of_preservesLimit
    (he : L.map (η.app X.left) = η.app (L.obj X.left)) :
    IsIso ((relativeUnit (Y := Y) η).app ((post (X := Y) L ⋙ pullback (η.app Y)).obj X)) := by
  apply (isIso_relativeUnit_app_iff (Y := Y) η _).mpr
  exact isPullback_unit_of_preservesLimit (Y := Y) η
    (IsPullback.of_hasPullback (L.map X.hom) (η.app Y)) he

omit [IsIso (L.map (η.app X.left))] in
/-- If pullbacks along `η.app Y` exist, `L` preserves the pullback for `X`, inverts the unit
at `Y`, and `L η = η L` at `X.left`, applying the relative construction to
the unit at `X` gives the unit at its image. -/
theorem map_relativeUnit_app_of_preservesLimit
    (he : L.map (η.app X.left) = η.app (L.obj X.left)) :
    (post (X := Y) L ⋙ pullback (η.app Y)).map ((relativeUnit (Y := Y) η).app X) =
      (relativeUnit (Y := Y) η).app ((post (X := Y) L ⋙ pullback (η.app Y)).obj X) := by
  let a := pullback.fst (L.map X.hom) (η.app Y)
  have ha : IsIso (L.map a) :=
    (L.map_isPullback (IsPullback.of_hasPullback (L.map X.hom) (η.app Y))).isIso_fst_of_isIso
  let P : Over Y := (post (X := Y) L ⋙ pullback (η.app Y)).obj X
  apply hom_ext_of_isPullback (G := (post (X := Y) L).obj P)
    (IsPullback.of_hasPullback _ _)
  simp only [Functor.comp_map, pullback_map_left, pullback.lift_fst, Functor.comp_obj,
    Functor.id_obj]
  -- Over.post has no projection lemmas for the structure map and underlying morphism.
  -- Unfold those two projections to apply the component formula.
  change a ≫ L.map ((relativeUnit (Y := Y) η).app X).left =
    ((relativeUnit (Y := Y) η).app P).left ≫ pullback.fst (L.map P.hom) (η.app Y)
  rw [relativeUnit_app_left_fst (Y := Y) η P]
  apply (cancel_mono (L.map a)).mp
  rw [Category.assoc, ← L.map_comp, relativeUnit_app_left_fst (Y := Y) η X, he]
  exact η.naturality a

end CategoryTheory.Over
