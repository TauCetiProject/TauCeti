/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import TauCeti.CategoryTheory.Comma.Over.Pullback

/-!
# Pulling a unit back to the original base

Let `η : 𝟭 C ⟶ L` be a natural transformation to an endofunctor. Pulling `L X ⟶ L Y`
back to `Y` gives a relative version of the unit for each `X ⟶ Y`.

* `CategoryTheory.Over.bijective_precomp_of_isPullback` gives unique extension into any
  object with cartesian unit square along any map over the base inverted by `L`.
* `CategoryTheory.Over.isPullback_and_bijective_precomp_of_preservesLimit` shows that the
  new projection has cartesian unit square and the relative unit has this extension property
  when `L` preserves this pullback, `L η` is invertible at the source and base, and
  `L η = η L` at the source.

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

/-- Suppose `P` is the pullback of `L X ⟶ L Y` along `η.app Y` and `L` preserves this
pullback. If `L η` is invertible at `X` and `Y` and agrees with `η L` at `X`, the unit
square of `P` is cartesian. Restriction along the induced map from `X` is bijective
for every target over `Y` with cartesian unit square. -/
theorem isPullback_and_bijective_precomp_of_preservesLimit (η : 𝟭 C ⟶ L)
    {a : P.left ⟶ L.obj X.left} (h : IsPullback a P.hom (L.map X.hom) (η.app Y))
    [PreservesLimit (cospan (L.map X.hom) (η.app Y)) L]
    [IsIso (L.map (η.app X.left))] [IsIso (L.map (η.app Y))]
    (he : L.map (η.app X.left) = η.app (L.obj X.left)) :
    IsPullback (η.app P.left) P.hom (L.map P.hom) (η.app Y) ∧
      ∀ Z : Over Y, IsPullback (η.app Z.left) Z.hom (L.map Z.hom) (η.app Y) →
        Function.Bijective (fun k : P ⟶ Z =>
          homMk (U := X) (h.lift _ _ (η.naturality X.hom).symm) (h.lift_snd ..) ≫ k) := by
  let j : X ⟶ P := homMk (h.lift _ _ (η.naturality X.hom).symm) (h.lift_snd ..)
  have ha : IsIso (L.map a) := (L.map_isPullback h).isIso_fst_of_isIso
  have hj : L.map j.left ≫ L.map a = L.map (η.app X.left) := by
    rw [← L.map_comp]
    simp [j]
  have hi : IsIso (L.map j.left) := by
    rw [(IsIso.eq_comp_inv _).mpr hj]
    infer_instance
  refine ⟨?_, fun Z hZ => bijective_precomp_of_isPullback j η hZ⟩
  have sq : IsPullback (L.map j.left) (L.map X.hom) (L.map P.hom) (𝟙 _) :=
    .of_horiz_isIso ⟨by rw [← L.map_comp, w, Category.comp_id]⟩
  have e : a ≫ L.map j.left = η.app P.left := by
    apply (cancel_mono (L.map a)).mp
    rw [Category.assoc, hj, he]
    exact η.naturality a
  simpa only [e, Category.comp_id] using h.paste_horiz sq

end CategoryTheory.Over
