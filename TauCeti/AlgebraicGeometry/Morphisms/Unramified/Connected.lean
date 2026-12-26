/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.Morphisms.FormallyUnramified.Basic

/-!
# Rigidity of morphisms into an unramified scheme

Let `s : Y ⟶ Z` be separated, unramified and locally of finite type, for instance finite étale.
Two morphisms `f, g : X ⟶ Y` over `Z` agree on an open and closed subscheme of `X`, their
equalizer (`TauCeti.AlgebraicGeometry.exists_isClopen_forall_comp_eq_iff_range_subset`). If `X` is
connected, `f` and `g` are therefore equal as soon as they agree on one nonempty test scheme
`W ⟶ X`, for instance at one residue field point of `X`
(`TauCeti.AlgebraicGeometry.ext_of_preconnectedSpace_of_formallyUnramified`).

## References

* The Stacks Project, [Tag 024T](https://stacks.math.columbia.edu/tag/024T).
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

variable {W X Y Z : Scheme.{u}}

/-- **Two morphisms into a separated unramified scheme agree on an open and closed subset.** If
`f, g : X ⟶ Y` lie over the same morphism to `Z`, there is an open and closed subset `E` of `X` such
that a morphism `q : W ⟶ X` satisfies `q ≫ f = q ≫ g` if and only if its image lies in `E`. -/
theorem exists_isClopen_forall_comp_eq_iff_range_subset {f g : X ⟶ Y} (s : Y ⟶ Z) [IsSeparated s]
    [FormallyUnramified s] [LocallyOfFiniteType s] (h : f ≫ s = g ≫ s) :
    ∃ E : Set X, IsClopen E ∧ ∀ {W : Scheme.{u}} (q : W ⟶ X), q ≫ f = q ≫ g ↔ Set.range q ⊆ E := by
  let X' : Over Z := Over.mk (f ≫ s)
  let Y' : Over Z := Over.mk s
  let f' : X' ⟶ Y' := Over.homMk f
  let g' : X' ⟶ Y' := Over.homMk g h.symm
  have : IsSeparated Y'.hom := by simpa only [Y', Over.mk_hom]
  have : FormallyUnramified Y'.hom := by simpa only [Y', Over.mk_hom]
  have : LocallyOfFiniteType Y'.hom := by simpa only [Y', Over.mk_hom]
  -- the equalizer is an open and closed subscheme of `X`
  let e : (equalizer f' g').left ⟶ X := (equalizer.ι f' g').left
  have he : e ≫ f = e ≫ g := by
    simpa only [Over.comp_left, f', g', Over.homMk_left] using
      congr(($(equalizer.condition f' g')).left)
  have : IsOpenImmersion e := inferInstanceAs (IsOpenImmersion (equalizer.ι f' g').left)
  have : IsClosedImmersion e := inferInstanceAs (IsClosedImmersion (equalizer.ι f' g').left)
  refine ⟨Set.range e, ⟨e.isClosedEmbedding.isClosed_range, e.isOpenEmbedding.isOpen_range⟩,
    fun {W} q ↦ ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩⟩
  · let q' : Over.mk (q ≫ f ≫ s) ⟶ X' := Over.homMk q
    have hq' : q' ≫ f' = q' ≫ g' := by
      ext1
      simpa only [Over.comp_left, q', f', g', Over.homMk_left] using hq
    have hl : (equalizer.lift q' hq').left ≫ e = q := by
      simpa only [Over.comp_left, q', Over.homMk_left] using
        congr(($(equalizer.lift_ι q' hq')).left)
    rintro _ ⟨w, rfl⟩
    exact ⟨(equalizer.lift q' hq').left w, by rw [← Scheme.Hom.comp_apply, hl]⟩
  · rw [← IsOpenImmersion.lift_fac e q hq, Category.assoc, Category.assoc, he]

/-- **Morphisms from a connected scheme into a separated unramified scheme are determined on any
nonempty test scheme.** Neither a reduced source nor a dominant test morphism is needed. -/
theorem ext_of_preconnectedSpace_of_formallyUnramified [PreconnectedSpace X] [Nonempty W]
    {f g : X ⟶ Y} (s : Y ⟶ Z) [IsSeparated s] [FormallyUnramified s] [LocallyOfFiniteType s]
    (h : f ≫ s = g ≫ s) (q : W ⟶ X) (hq : q ≫ f = q ≫ g) : f = g := by
  obtain ⟨E, hE, hEq⟩ := exists_isClopen_forall_comp_eq_iff_range_subset s h
  have hne : E.Nonempty := (Set.range_nonempty q).mono ((hEq q).mp hq)
  simpa using (hEq (𝟙 X)).mpr (by simp [hE.eq_univ hne])

end TauCeti.AlgebraicGeometry
