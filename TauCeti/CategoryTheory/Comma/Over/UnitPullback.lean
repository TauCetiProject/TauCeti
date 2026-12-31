/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Localization.Bousfield
import TauCeti.CategoryTheory.Comma.Over.Pullback

/-!
# Pulling a unit back to the original base

Let `η : 𝟭 C ⟶ L` be a natural transformation to an endofunctor. Pulling `L X ⟶ L Y`
back to `Y` gives a relative version of the unit for each `X ⟶ Y`.

* `CategoryTheory.Over.bijective_precomp_of_isPullback` gives unique extension into any
  object with cartesian unit square along any map over the base inverted by `L`.
* `CategoryTheory.Over.isIso_map_lift_of_preservesLimit` shows that `L` inverts the
  relative unit when it preserves this pullback, inverts the unit at `X` and sends
  the unit at `Y` to a monomorphism.
* Under the same assumptions, `CategoryTheory.Over.isLocal_homMk_of_preservesLimit`
  gives unique extension along the relative unit into objects with cartesian unit square.
* When `L` preserves this pullback, `L η` is invertible at `X` and mono at `Y`, and
  `L η = η L` at `X`, `CategoryTheory.Over.isPullback_unit_of_preservesLimit` shows
  that the new projection has cartesian unit square.
* When `L` preserves this pullback and `L η = η L` at `X`,
  `CategoryTheory.Over.comp_map_lift_of_preservesLimit` shows that the first projection
  followed by the image under `L` of a lift of the unit at `X` over `Y` is the unit
  at the pullback.

## References

* Peter Scholze, *Étale cohomology of diamonds*, Proposition 18.6, pp. 103–104,
  for the application to relative compactification on test objects.
-/

public section

namespace CategoryTheory.Over

open Limits

variable {C : Type*} [Category* C] {L : C ⥤ C} {Y : C} {X P Z : Over Y}

/-- If `L` inverts the underlying map of `j` over `Y` and the naturality square of
`η : 𝟭 C ⟶ L` at the projection of `Z` is cartesian, maps to `Z` extend uniquely along `j`. -/
theorem bijective_precomp_of_isPullback (j : X ⟶ P) (η : 𝟭 C ⟶ L)
    [IsIso (L.map j.left)] (hZ : IsPullback (η.app Z.left) Z.hom (L.map Z.hom) (η.app Y)) :
    Function.Bijective (fun k : P ⟶ Z => j ≫ k) := by
  have extZ {T : Over Y} {k l : T ⟶ Z}
      (e : k.left ≫ η.app Z.left = l.left ≫ η.app Z.left) : k = l :=
    hom_ext_of_isPullback (G := Over.mk (L.map Z.hom)) hZ e
  constructor
  · intro k l e
    apply extZ
    have eq : L.map k.left = L.map l.left := by
      apply (cancel_epi (L.map j.left)).mp
      simpa only [comp_left, L.map_comp] using congrArg (fun u : X ⟶ Z => L.map u.left) e
    exact (η.naturality k.left).trans ((congrArg (η.app P.left ≫ ·) eq).trans
      (η.naturality l.left).symm)
  · intro h
    have fac : inv (L.map j.left) ≫ L.map h.left ≫ L.map Z.hom = L.map P.hom := by
      rw [← L.map_comp, w, ← w j, L.map_comp, IsIso.inv_hom_id_assoc]
    have comm : (η.app P.left ≫ inv (L.map j.left) ≫ L.map h.left) ≫ L.map Z.hom =
        P.hom ≫ η.app Y := by
      rw [Category.assoc, Category.assoc, fac]
      exact (η.naturality P.hom).symm
    refine ⟨homMk (hZ.lift _ _ comm) (hZ.lift_snd ..), ?_⟩
    apply extZ
    simp only [comp_left, homMk_left, Category.assoc, IsPullback.lift_fst]
    have hj : j.left ≫ η.app P.left = η.app X.left ≫ L.map j.left := η.naturality j.left
    rw [reassoc_of% hj, IsIso.hom_inv_id_assoc]
    exact (η.naturality h.left).symm

variable (η : 𝟭 C ⟶ L) {a : P.left ⟶ L.obj X.left}
  (h : IsPullback a P.hom (L.map X.hom) (η.app Y))
  [PreservesLimit (cospan (L.map X.hom) (η.app Y)) L]
  [IsIso (L.map (η.app X.left))] [Mono (L.map (η.app Y))]

/-- If `L` preserves the pullback `h`, inverts the unit at `X` and sends the unit at `Y`
to a monomorphism, it inverts the induced map from `X` to the pullback. -/
theorem isIso_map_lift_of_preservesLimit :
    IsIso (L.map (h.lift _ _ (η.naturality X.hom).symm)) := by
  let j := h.lift _ _ (η.naturality X.hom).symm
  have hj : L.map j ≫ L.map a = L.map (η.app X.left) := by
    rw [← L.map_comp, h.lift_fst]
  have hm : Mono (L.map a) := (L.map_isPullback h).mono_fst_of_mono
  have hs : IsSplitEpi (L.map a) :=
    IsSplitEpi.mk' ⟨inv (L.map (η.app X.left)) ≫ L.map j, by
      rw [Category.assoc, hj, IsIso.inv_hom_id]⟩
  have ha : IsIso (L.map a) := isIso_of_mono_of_isSplitEpi _
  exact IsIso.of_isIso_fac_right hj

/-- If `L` preserves the pullback `h`, inverts the unit at `X` and sends the unit at `Y`
to a monomorphism, the relative unit is local for the property of having cartesian unit square. -/
theorem isLocal_homMk_of_preservesLimit :
    ObjectProperty.isLocal
      (fun Z : Over Y => IsPullback (η.app Z.left) Z.hom (L.map Z.hom) (η.app Y))
      (homMk (U := X) (V := P) (h.lift _ _ (η.naturality X.hom).symm) (h.lift_snd ..)) := by
  intro Z hZ
  let j : X ⟶ P := homMk (h.lift _ _ (η.naturality X.hom).symm) (h.lift_snd ..)
  have hi : IsIso (L.map j.left) := by
    simpa only [j, homMk_left] using isIso_map_lift_of_preservesLimit η h
  exact bijective_precomp_of_isPullback j η hZ

omit [IsIso (L.map (η.app X.left))] [Mono (L.map (η.app Y))] in
include h in
/-- If `L` preserves the pullback `h` and `L η = η L` at `X`, the first projection
followed by the image of a lift of the unit at `X` over `Y` is the unit at the pullback. -/
theorem comp_map_lift_of_preservesLimit
    (he : L.map (η.app X.left) = η.app (L.obj X.left))
    {j : X.left ⟶ P.left} (hj : j ≫ a = η.app X.left) (hw : j ≫ P.hom = X.hom) :
    a ≫ L.map j = η.app P.left := by
  apply (L.map_isPullback h).hom_ext
  · rw [Category.assoc, ← L.map_comp, hj, he]
    exact η.naturality a
  · rw [Category.assoc, ← L.map_comp, hw, h.w]
    exact η.naturality P.hom

include h in
/-- If `L` preserves the pullback `h`, inverts the unit at `X`, sends the unit at `Y`
to a monomorphism and satisfies `L η = η L` at `X`, the unit square at the projection
of `P` is cartesian. -/
theorem isPullback_unit_of_preservesLimit
    (he : L.map (η.app X.left) = η.app (L.obj X.left)) :
    IsPullback (η.app P.left) P.hom (L.map P.hom) (η.app Y) := by
  let j := h.lift _ _ (η.naturality X.hom).symm
  have hi : IsIso (L.map j) := isIso_map_lift_of_preservesLimit η h
  have sq : IsPullback (L.map j) (L.map X.hom) (L.map P.hom) (𝟙 _) :=
    .of_horiz_isIso ⟨by rw [← L.map_comp, h.lift_snd, Functor.id_map, Category.comp_id]⟩
  have e : a ≫ L.map j = η.app P.left :=
    comp_map_lift_of_preservesLimit η h he (h.lift_fst ..) (h.lift_snd ..)
  simpa only [e, Category.comp_id] using h.paste_horiz sq

end CategoryTheory.Over
