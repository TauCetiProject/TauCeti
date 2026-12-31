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
* When `L` preserves this pullback and sends the units at `X` and `Y` to a strong epimorphism
  and a monomorphism, respectively, `CategoryTheory.Over.isLocal_homMk_of_preservesLimit`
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

/-- Suppose `L.map j.left` is epi and the unit at `X` factors through `j.left` via a map
`a` over the unit at `Y`. If the unit square at `Z` is cartesian, maps to `Z` extend
uniquely along `j`. -/
private theorem bijective_precomp_of_epi_of_isPullback (j : X ⟶ P) (η : 𝟭 C ⟶ L)
    [Epi (L.map j.left)] (a : P.left ⟶ L.obj X.left) (hj : j.left ≫ a = η.app X.left)
    (ha : a ≫ L.map X.hom = P.hom ≫ η.app Y)
    (hZ : IsPullback (η.app Z.left) Z.hom (L.map Z.hom) (η.app Y)) :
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
    have comm : (a ≫ L.map h.left) ≫ L.map Z.hom = P.hom ≫ η.app Y := by
      rw [Category.assoc, ← L.map_comp, w, ha]
    refine ⟨homMk (hZ.lift _ _ comm) (hZ.lift_snd ..), ?_⟩
    apply extZ
    simp only [comp_left, homMk_left, Category.assoc, IsPullback.lift_fst]
    rw [reassoc_of% hj]
    exact (η.naturality h.left).symm

/-- If `L` inverts the underlying map of `j` over `Y` and the naturality square of
`η : 𝟭 C ⟶ L` at the projection of `Z` is cartesian, maps to `Z` extend uniquely along `j`. -/
theorem bijective_precomp_of_isPullback (j : X ⟶ P) (η : 𝟭 C ⟶ L)
    [IsIso (L.map j.left)] (hZ : IsPullback (η.app Z.left) Z.hom (L.map Z.hom) (η.app Y)) :
    Function.Bijective (fun k : P ⟶ Z => j ≫ k) := by
  refine bijective_precomp_of_epi_of_isPullback j η (η.app P.left ≫ inv (L.map j.left))
    ?_ ?_ hZ
  · have hj : j.left ≫ η.app P.left = η.app X.left ≫ L.map j.left := η.naturality j.left
    rw [← Category.assoc, hj, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  · have fac : inv (L.map j.left) ≫ L.map X.hom = L.map P.hom := by
      rw [← w j, L.map_comp, IsIso.inv_hom_id_assoc]
    rw [Category.assoc, fac]
    exact (η.naturality P.hom).symm

variable (η : 𝟭 C ⟶ L) {a : P.left ⟶ L.obj X.left}
  (h : IsPullback a P.hom (L.map X.hom) (η.app Y))
  [PreservesLimit (cospan (L.map X.hom) (η.app Y)) L]

include h in
/-- Suppose `L` preserves `h`, sends the unit at `Y` to a monomorphism and sends the unit
at `X` to a strong epimorphism. If the latter factors through `L.map a` via `L.map j`,
then `L.map a` is invertible. -/
private theorem isIso_map_fst_of_strongEpi
    [StrongEpi (L.map (η.app X.left))] [Mono (L.map (η.app Y))]
    {j : X.left ⟶ P.left} (hj : L.map j ≫ L.map a = L.map (η.app X.left)) :
    IsIso (L.map a) := by
  have hm : Mono (L.map a) := (L.map_isPullback h).mono_fst_of_mono
  have hs : StrongEpi (L.map j ≫ L.map a) := by
    rw [hj]
    infer_instance
  have ha : StrongEpi (L.map a) := strongEpi_of_strongEpi (L.map j) (L.map a)
  exact isIso_of_mono_of_strongEpi _

/-- If `L` preserves the pullback `h`, inverts the unit at `X` and sends the unit at `Y`
to a monomorphism, it inverts the induced map from `X` to the pullback. -/
theorem isIso_map_lift_of_preservesLimit
    [IsIso (L.map (η.app X.left))] [Mono (L.map (η.app Y))] :
    IsIso (L.map (h.lift _ _ (η.naturality X.hom).symm)) := by
  let j := h.lift _ _ (η.naturality X.hom).symm
  have hj : L.map j ≫ L.map a = L.map (η.app X.left) := by
    rw [← L.map_comp, h.lift_fst]
  have ha : IsIso (L.map a) := isIso_map_fst_of_strongEpi η h hj
  exact IsIso.of_isIso_fac_right hj

/-- If `L` preserves the pullback `h` and sends the units at `X` and `Y` to a strong epimorphism
and a monomorphism, respectively, the relative unit is local for the property of having
cartesian unit square. -/
theorem isLocal_homMk_of_preservesLimit
    [StrongEpi (L.map (η.app X.left))] [Mono (L.map (η.app Y))] :
    ObjectProperty.isLocal
      (fun Z : Over Y => IsPullback (η.app Z.left) Z.hom (L.map Z.hom) (η.app Y))
      (homMk (U := X) (V := P) (h.lift _ _ (η.naturality X.hom).symm) (h.lift_snd ..)) := by
  intro Z hZ
  let j : X ⟶ P := homMk (h.lift _ _ (η.naturality X.hom).symm) (h.lift_snd ..)
  have hj : j.left ≫ a = η.app X.left := by
    simp only [j, homMk_left, IsPullback.lift_fst]
  have e : L.map j.left ≫ L.map a = L.map (η.app X.left) := by
    rw [← L.map_comp, hj]
  have ha : IsIso (L.map a) := isIso_map_fst_of_strongEpi η h e
  have he : Epi (L.map j.left) := by
    apply (epi_comp_iff_of_isIso _ (L.map a)).mp
    rw [e]
    infer_instance
  exact bijective_precomp_of_epi_of_isPullback j η a hj h.w hZ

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
    [IsIso (L.map (η.app X.left))] [Mono (L.map (η.app Y))]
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
