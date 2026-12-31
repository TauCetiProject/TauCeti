/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Localization.Bousfield
import TauCeti.CategoryTheory.Comma.Over.UnitPullback
import TauCeti.CategoryTheory.Comma.Over.Pullback

/-!
# The relative unit on a slice

A natural transformation `e : F ⟶ G` gives a map on slices over `Y` by applying
`G` and pulling back along `e.app Y`. For `F = 𝟭 C` this gives the unit used to
extend maps over the base in relative compactification.

* `CategoryTheory.Over.relativeUnit` transposes `postMap e` when pullbacks along
  `e.app Y` exist. `CategoryTheory.Over.relativeUnit_app` gives the transpose at each
  object. `CategoryTheory.Over.relativeUnit_app_left_fst` and
  `CategoryTheory.Over.relativeUnit_app_left_snd` give its projections.
  `CategoryTheory.Over.isIso_relativeUnit_app_iff` characterizes
  its invertible components by cartesian naturality squares.
* For `η : 𝟭 C ⟶ L`, suppose `L` preserves the pullback for `X` and sends the units at
  `X.left` and `Y` to a strong epimorphism and a monomorphism, respectively. Then
  `CategoryTheory.Over.isLocal_relativeUnit_app_of_preservesLimit` gives unique extension
  into objects with invertible relative unit.
* If `L` preserves the pullback for `X`, inverts the unit at `X.left`, sends the unit at
  `Y` to a monomorphism and satisfies `L η = η L` at `X.left`,
  `CategoryTheory.Over.isIso_relativeUnit_app_obj_of_preservesLimit` gives invertibility
  at the image of `X`.
* With just preservation of the pullback and `L η = η L` at `X.left`,
  `CategoryTheory.Over.map_relativeUnit_app_of_preservesLimit` identifies the unit
  at the image with the image of the unit.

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

section

variable {T D : Type*} [Category* T] [Category* D] {F G : T ⥤ D} {Y : T}
  (e : F ⟶ G) [HasPullbacksAlong (e.app Y)]

/-- When pullbacks along `e.app Y` exist, the relative unit is the transpose of
`postMap e` under the base change adjunction. -/
noncomputable def relativeUnit : post F ⟶ post G ⋙ pullback (e.app Y) where
  app X := (mapPullbackAdj (e.app Y)).homEquiv ((post F).obj X) ((post G).obj X) ((postMap e).app X)
  naturality {X Z} f :=
    (mapPullbackAdj (e.app Y)).homEquiv_naturality_left_square ((post F).map f)
      ((postMap e).app Z) ((postMap e).app X) ((post G).map f) ((postMap e).naturality f)

/-- When pullbacks along `e.app Y` exist, the component is the adjoint transpose
of the map induced by `e`. -/
theorem relativeUnit_app (X : Over Y) :
    (relativeUnit e).app X =
      (mapPullbackAdj (e.app Y)).homEquiv ((post F).obj X) ((post G).obj X) ((postMap e).app X) :=
  (rfl)

/-- When pullbacks along `e.app Y` exist, the first projection of the relative unit
is the component of the transformation at the source. -/
@[reassoc (attr := simp)]
theorem relativeUnit_app_left_fst (X : Over Y) :
    ((relativeUnit e).app X).left ≫ pullback.fst (G.map X.hom) (e.app Y) = e.app X.left := by
  rw [relativeUnit_app]
  exact mapPullbackAdj_homEquiv_left_fst (e.app Y) ((postMap e).app X)

/-- When pullbacks along `e.app Y` exist, the second projection of the relative unit
is the image of the structure map under `F`. -/
@[reassoc (attr := simp)]
theorem relativeUnit_app_left_snd (X : Over Y) :
    ((relativeUnit e).app X).left ≫ pullback.snd (G.map X.hom) (e.app Y) = F.map X.hom :=
  w ((relativeUnit e).app X)

/-- When pullbacks along `e.app Y` exist, the relative unit at `X` is invertible
exactly when the naturality square at its structure map is cartesian. -/
theorem isIso_relativeUnit_app_iff (X : Over Y) :
    IsIso ((relativeUnit e).app X) ↔
      IsPullback (e.app X.left) (F.map X.hom) (G.map X.hom) (e.app Y) := by
  rw [relativeUnit_app]
  exact isIso_mapPullbackAdj_homEquiv_iff (e.app Y) ((postMap e).app X)

end

variable {C : Type*} [Category* C] {L : C ⥤ C} {Y : C}
  (η : 𝟭 C ⟶ L) [HasPullbacksAlong (η.app Y)]
variable (X : Over Y) [PreservesLimit (cospan (L.map X.hom) (η.app Y)) L]

/-- Suppose pullbacks along `η.app Y` exist and `L` preserves the pullback for `X`.
If `L` sends the units at `X.left` and `Y` to a strong epimorphism and a monomorphism,
respectively, maps from `X` to an object with invertible relative unit extend uniquely
along the relative unit at `X`. -/
theorem isLocal_relativeUnit_app_of_preservesLimit
    [StrongEpi (L.map (η.app X.left))] [Mono (L.map (η.app Y))] :
    ObjectProperty.isLocal (fun Z : Over Y => IsIso ((relativeUnit η).app Z))
      ((relativeUnit η).app X) := by
  let P : Over Y := (post (X := Y) L ⋙ pullback (η.app Y)).obj X
  let h : IsPullback (pullback.fst (L.map X.hom) (η.app Y)) P.hom (L.map X.hom) (η.app Y) :=
    IsPullback.of_hasPullback _ _
  have hj : (relativeUnit η).app X =
      homMk (U := X) (V := P) (h.lift _ _ (η.naturality X.hom).symm) (h.lift_snd ..) := by
    apply hom_ext_of_isPullback (G := (post (X := Y) L).obj X) h
    exact (relativeUnit_app_left_fst η X).trans (h.lift_fst ..).symm
  rw [hj]
  intro Z hZ
  exact isLocal_homMk_of_preservesLimit (X := X) (P := P) η h Z
    ((isIso_relativeUnit_app_iff η Z).mp hZ)

/-- Suppose pullbacks along `η.app Y` exist and `L` preserves the pullback for `X`.
If `L` inverts the unit at `X.left`, sends the unit at `Y` to a monomorphism and satisfies
`L η = η L` at `X.left`, the relative unit at the image is invertible. -/
theorem isIso_relativeUnit_app_obj_of_preservesLimit
    [IsIso (L.map (η.app X.left))] [Mono (L.map (η.app Y))]
    (he : L.map (η.app X.left) = η.app (L.obj X.left)) :
    IsIso ((relativeUnit (Y := Y) η).app ((post (X := Y) L ⋙ pullback (η.app Y)).obj X)) := by
  apply (isIso_relativeUnit_app_iff (Y := Y) η _).mpr
  exact isPullback_unit_of_preservesLimit (Y := Y) η
    (IsPullback.of_hasPullback (L.map X.hom) (η.app Y)) he

/-- If `L` preserves the pullback for `X` and satisfies `L η = η L` at `X.left`, applying
the relative construction to the unit at `X` gives the unit at its image. -/
theorem map_relativeUnit_app_of_preservesLimit
    (he : L.map (η.app X.left) = η.app (L.obj X.left)) :
    (post (X := Y) L ⋙ pullback (η.app Y)).map ((relativeUnit (Y := Y) η).app X) =
      (relativeUnit (Y := Y) η).app ((post (X := Y) L ⋙ pullback (η.app Y)).obj X) := by
  let P : Over Y := (post (X := Y) L ⋙ pullback (η.app Y)).obj X
  apply hom_ext_of_isPullback (G := (post (X := Y) L).obj P)
    (IsPullback.of_hasPullback _ _)
  simp only [Functor.comp_map, pullback_map_left, pullback.lift_fst, Functor.comp_obj]
  dsimp only [post_obj, post_map, mk_left, mk_hom, homMk_left]
  exact (comp_map_lift_of_preservesLimit (X := X) (P := P) η
    (IsPullback.of_hasPullback (L.map X.hom) (η.app Y)) he
    (relativeUnit_app_left_fst η X) (relativeUnit_app_left_snd η X)).trans
    (relativeUnit_app_left_fst η P).symm

end CategoryTheory.Over
